import AlonCoarseBound
import AlonProgressionTests

open Finset Real AlonCoarseBound
open scoped Pointwise
namespace AlonSpatial

variable {G ι κ : Type*} [Fintype G] [Nonempty G] [DecidableEq G]
variable {N w : ℕ} [NeZero N]

def cells (E : (ZMod N × Fin w) ↪ G) (D : Finset (ZMod N)) : Finset G :=
  (D ×ˢ univ).map E

noncomputable def marked (E : (ZMod N × Fin w) ↪ G) (F : Finset G) : Finset (ZMod N) :=
  univ.filter fun c => ∃ j, E (c,j) ∈ F

omit [Fintype G] [Nonempty G] in
theorem disjoint_cells (E : (ZMod N × Fin w) ↪ G) (F : Finset G) (D : Finset (ZMod N)) :
    Disjoint (marked E F) D ↔ Disjoint F (cells E D) := by
  classical
  constructor
  · intro hd
    apply Finset.disjoint_left.mpr
    intro x hx hx'
    obtain ⟨⟨c,j⟩,hc,rfl⟩ := mem_map.mp hx'
    exact Finset.disjoint_left.mp hd (mem_filter.mpr ⟨mem_univ _,⟨j,hx⟩⟩) (mem_product.mp hc).1
  · intro hd
    apply Finset.disjoint_left.mpr
    intro c hc hD
    obtain ⟨j,hj⟩ := (mem_filter.mp hc).2
    exact Finset.disjoint_left.mp hd hj (mem_map.mpr ⟨(c,j),mem_product.mpr ⟨hD,mem_univ _⟩,rfl⟩)

private theorem hit_grids (I : Finset ι) (E : ι → (ZMod N × Fin w) ↪ G)
    (J : Finset κ) (fam : κ → Finset (Finset (ZMod N))) (len : κ → ℕ)
    {b m : ℕ} (hb : 1 < b) (hcount : I.card*J.card < b^2)
    (hf : ∀ t ∈ J, (fam t).card ≤ b^(len t))
    (q : ℝ) (hm : q*Fintype.card G ≤ m) :
    ∃ F : Finset G, F.card ≤ m ∧ ∀ i ∈ I, ∀ t ∈ J, ∀ D ∈ fam t,
      Disjoint (marked (E i) F) D → (q*w)*D.card ≤ ((len t:ℝ)+2)*log b := by
  classical
  let lift (z : ι × κ) := (fam z.2).image (cells (E z.1))
  obtain ⟨F,hF,hit⟩ := AlonHitting.hit_families (G := G) (I ×ˢ J) lift
    (fun z => len z.2) hb (by simpa using hcount)
    (fun z hz => card_image_le.trans (hf _ (mem_product.mp hz).2)) q hm
  refine ⟨F,hF,?_⟩
  intro i hi t ht D hD hd
  have H := hit (i,t) (mem_product.mpr ⟨hi,ht⟩) (cells (E i) D)
    (mem_image.mpr ⟨D,hD,rfl⟩) ((disjoint_cells ..).mp hd)
  simpa [cells,mul_assoc,mul_left_comm,mul_comm] using H

/-- A single ambient forbidden set transfers the cyclic independence bound
to all listed grids. Each coarse sum corresponds to w disjoint ambient sites. -/
theorem grid_bound (I : Finset ι) (E : ι → (ZMod N × Fin w) ↪ G)
    (U L m b : ℕ) (hU : 0 < U) (hL : 0 < L)
    (hb : 4*N ≤ b) (hlog : log (b:ℝ) ≤ L)
    (num : I.card*(limit U L+1) < b^2)
    (q : ℝ) (density : 1/(U:ℝ)^2 ≤ q*w)
    (budget : q*Fintype.card G ≤ m) :
    ∃ F : Finset G, F.card ≤ 2*m ∧ ∀ i ∈ I, ∀ B : Finset (ZMod N),
      Disjoint F (cells (E i) (B+B)) → B.card < limit U L := by
  classical
  let s := limit U L
  let k := blockSize U L
  let len := fun t => lengthAt s t L
  have hn := NeZero.pos N
  have hb' : 1 < b := by omega
  have hlogN : log (4*(N:ℝ)) ≤ L :=
    (Real.log_le_log (by positivity) (by exact_mod_cast hb)).trans hlog
  obtain ⟨F₁,hF₁,H₁⟩ := hit_grids I E (range (s+1)) (fun t => AlonFourier.family N s t (len t))
    len hb' (by simpa [s] using num)
    (fun t _ => (AlonFourier.family_card ..).trans (Nat.pow_le_pow_left hb _)) q budget
  have ni : I.card < b^2 := by
    exact (Nat.le_mul_of_pos_right I.card (Nat.succ_pos (limit U L))).trans_lt num
  obtain ⟨F₂,hF₂,H₂⟩ := hit_grids I E ({()} : Finset Unit) (fun _ => rect N k)
    (fun _ => 2*k) hb' (by simpa using ni)
    (fun _ _ => (rect_card k).trans (Nat.pow_le_pow_left hb _)) q budget
  refine ⟨F₁ ∪ F₂,(card_union_le ..).trans (by omega),?_⟩
  intro i hi B hB
  let F := marked (E i) (F₁ ∪ F₂)
  apply root_of_tests U L hU hL hlogN F _ _ B ((disjoint_cells ..).mpr hB)
  · intro t ht D hD hd
    have hd₁ := ((disjoint_cells ..).mp hd).mono_left subset_union_left
    have H := H₁ i hi t (mem_range.mpr (Nat.lt_succ_of_le ht)) D hD ((disjoint_cells ..).mpr hd₁)
    exact (mul_le_mul_of_nonneg_right density (by positivity)).trans
      (H.trans (mul_le_mul_of_nonneg_left hlog (by positivity)))
  · intro D hD hd
    have hd₂ := ((disjoint_cells ..).mp hd).mono_left subset_union_right
    have H := H₂ i hi () (mem_singleton_self _) D hD ((disjoint_cells ..).mpr hd₂)
    push_cast at H
    exact (mul_le_mul_of_nonneg_right density (by positivity)).trans
      (H.trans (mul_le_mul_of_nonneg_left hlog (by positivity)))

#print axioms grid_bound
end AlonSpatial

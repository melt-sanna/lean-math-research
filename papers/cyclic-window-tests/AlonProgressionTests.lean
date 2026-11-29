import AlonHitting
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Analysis.Real.Sqrt

open Finset Real
open scoped Pointwise

namespace AlonProgressionTests

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- Indices of entries missing from a specified row of an arithmetic progression. -/
def gaps (A : Finset G) (a d : G) (w : ℕ) : Finset ℕ :=
  (range w).filter fun i => a + i • d ∉ A

/-- The offsets certified by counting decompositions using indices smaller than w. -/
def middle (d : G) (w e : ℕ) : Finset G :=
  ((range w).filter fun i => 2*e ≤ i).image fun i => i • d

theorem dense_rows (A B : Finset G) (d : G) (w e : ℕ)
    (h : ∀ a ∈ B, (gaps A a d w).card ≤ e) :
    B+B+middle d w e ⊆ A+A := by
  intro x hx
  obtain ⟨z,hz,y,hy,rfl⟩ := mem_add.mp hx
  obtain ⟨a,ha,b,hb,rfl⟩ := mem_add.mp hz
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
  obtain ⟨hiw,hei⟩ := mem_filter.mp hi
  have hiw' := mem_range.mp hiw
  let bad := gaps A a d w ∪ (gaps A b d w).image (fun v => i-v)
  have cap : bad.card ≤ 2*e :=
    (card_union_le ..).trans ((Nat.add_le_add (h _ ha) (card_image_le.trans (h _ hb))).trans
      (by omega))
  have hex : ¬ range (i+1) ⊆ bad := by
    intro hs
    have H := card_le_card hs
    rw [card_range] at H
    omega
  obtain ⟨u,hu,hu'⟩ := Set.not_subset.mp hex
  have hui : u ≤ i := by simpa using (mem_range.mp hu)
  have huA : a+u • d ∈ A := by
    by_contra hh
    exact hu' (mem_union_left _ (mem_filter.mpr ⟨mem_range.mpr (by omega),hh⟩))
  have hvA : b+(i-u) • d ∈ A := by
    by_contra hh
    apply hu' (mem_union_right _ (mem_image.mpr ⟨i-u,?_,by omega⟩))
    exact mem_filter.mpr ⟨mem_range.mpr (by omega),hh⟩
  have hh : u • d+(i-u) • d = i • d := by rw [← add_nsmul]; congr 1; omega
  exact mem_add.mpr ⟨_,huA,_,hvA,by rw [←hh]; abel⟩

variable [Fintype G]

private def tests (n b : ℕ) : Finset (Finset G) :=
  (((univ : Finset G).powersetCard b) ×ˢ
    ((univ : Finset G) ×ˢ (range (n+1) ×ˢ range (n+1)))).image
    (fun z => z.1+z.1+middle z.2.1 z.2.2.1 z.2.2.2)

private theorem tests_card (b : ℕ) :
    (tests (G := G) (Fintype.card G) b).card ≤ (4*Fintype.card G)^(b+3) := by
  let n := Fintype.card G
  have hn : 0 < n := Fintype.card_pos
  have h₁ : n ≤ 4*n := by omega
  have h₂ : n+1 ≤ 4*n := by omega
  calc
    _ ≤ n.choose b * (n*((n+1)*(n+1))) := card_image_le.trans_eq (by simp [n])
    _ ≤ (4*n)^b * ((4*n)*((4*n)*(4*n))) := by
      exact Nat.mul_le_mul ((Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left h₁ _))
        (Nat.mul_le_mul h₁ (Nat.mul_le_mul h₂ h₂))
    _ = _ := by rw [pow_add]; ring

/-- One forbidden set works for all directions, widths, defects, roots and sets of row starts. -/
theorem simultaneous (q : ℝ) (m : ℕ) (budget : q*(Fintype.card G) ≤ m) :
    ∃ F : Finset G, F.card ≤ m ∧
      ∀ A B : Finset G, ∀ d : G, ∀ w e : ℕ, w ≤ Fintype.card G → e ≤ w →
        Disjoint F (A+A) → (∀ a ∈ B, (gaps A a d w).card ≤ e) →
        q*((B+B+middle d w e).card:ℝ) ≤ (B.card+5:ℝ)*log (4*Fintype.card G) := by
  classical
  let n := Fintype.card G
  have hn : 0 < n := Fintype.card_pos
  obtain ⟨F,hF,hit⟩ := AlonHitting.hit_families (G := G) (range (n+1)) (tests n)
    (fun b => b+3) (b := 4*n) (by omega) (by rw [card_range]; nlinarith)
    (fun b _ => tests_card b) q budget
  refine ⟨F,hF,?_⟩
  intro A B d w e hw he hd hdense
  have hmem : B+B+middle d w e ∈ tests n B.card := by
    apply mem_image.mpr
    refine ⟨(B,d,w,e),mem_product.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,rfl⟩,
      mem_product.mpr ⟨mem_univ _, mem_product.mpr ⟨mem_range.mpr ?_,mem_range.mpr ?_⟩⟩⟩,rfl⟩
    all_goals dsimp [n]; omega
  have H := hit B.card (mem_range.mpr (Nat.lt_succ_of_le (card_le_univ B))) _ hmem
    (hd.mono_right (dense_rows A B d w e hdense))
  push_cast at H
  convert H using 1
  dsimp [n]
  ring_nf

/-- Square-root many forbidden values suffice for this spatial constraint. -/
theorem square_root :
    ∃ F : Finset G, F.card ≤ ⌈√(Fintype.card G:ℝ)⌉₊ ∧
      ∀ A B : Finset G, ∀ d : G, ∀ w e : ℕ, w ≤ Fintype.card G → e ≤ w →
        Disjoint F (A+A) → (∀ a ∈ B, (gaps A a d w).card ≤ e) →
        ((B+B+middle d w e).card:ℝ) ≤
          (B.card+5:ℝ)*log (4*Fintype.card G)*√(Fintype.card G:ℝ) := by
  let N : ℝ := Fintype.card G
  have hN : 0 < N := by
    dsimp [N]
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card G)
  have hS := Real.sqrt_pos.mpr hN
  have hsq := Real.sq_sqrt hN.le
  have budget : 1/√N*N ≤ ⌈√N⌉₊ := by
    calc
      _ = √N := by field_simp; nlinarith
      _ ≤ _ := Nat.le_ceil _
  obtain ⟨F,hF,H⟩ := simultaneous (G := G) (1/√N) _ budget
  refine ⟨F,hF,?_⟩
  intro A B d w e hw he hd hg
  have HH := H A B d w e hw he hd hg
  rw [one_div,←div_eq_inv_mul] at HH
  exact (div_le_iff₀ hS).mp HH

#print axioms square_root
end AlonProgressionTests

import AlonCyclicRows
import Mathlib.Data.Nat.Find

open Finset Real AlonCyclicRows AlonCoarseBound
open scoped Pointwise
namespace AlonResidual

private theorem exclude_small {G : Type*} [Fintype G] [DecidableEq G] [AddCommGroup G]
    (F : Finset G) (s b : ℕ)
    (more : (∑ i ∈ range s, (Fintype.card G).choose i) < (Fintype.card G - F.card).choose b) :
    ∃ T : Finset G, F ⊆ T ∧ T.card ≤ F.card+b ∧
      ∀ A : Finset G, A+A=Tᶜ → s ≤ A.card := by
  classical
  let candidates : Finset (Finset G) := (range s).biUnion (fun i => univ.powersetCard i)
  let extra := Fᶜ.powersetCard b
  have hc : candidates.card ≤ ∑ i ∈ range s, (Fintype.card G).choose i := by
    exact (card_biUnion_le).trans_eq (by simp)
  have he : extra.card = (Fintype.card G-F.card).choose b := by simp [extra,card_compl]
  let outputs := candidates.image (fun A => (A+A)ᶜ \ F)
  have hlt : outputs.card < extra.card := card_image_le.trans_lt (hc.trans_lt (more.trans_eq he.symm))
  have hx : ∃ X ∈ extra, X ∉ outputs := by
    by_contra! h
    exact (not_le_of_gt hlt) (card_le_card h)
  obtain ⟨X,hX,hn⟩ := hx
  obtain ⟨hXF,hb⟩ := mem_powersetCard.mp hX
  refine ⟨F ∪ X,subset_union_left,(card_union_le ..).trans_eq (by rw [hb]),?_⟩
  intro A hA
  by_contra! hsmall
  have hCA : A ∈ candidates := mem_biUnion.mpr ⟨A.card,mem_range.mpr hsmall,
    mem_powersetCard.mpr ⟨subset_univ _,rfl⟩⟩
  apply hn (mem_image.mpr ⟨A,hCA,?_⟩)
  rw [hA,compl_compl]
  ext x
  simp only [mem_sdiff,mem_union]
  constructor
  · rintro ⟨h | h,hh⟩
    · exact (hh h).elim
    · exact h
  · intro h
    exact ⟨Or.inr h,mem_compl.mp (hXF h)⟩

private theorem sum_small (n s : ℕ) (hn : 0 < n) :
    (∑ i ∈ range s, n.choose i) ≤ (n+1)^s := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [sum_range_succ,pow_succ]
    have h := (Nat.choose_le_pow n s).trans (Nat.pow_le_pow_left (Nat.le_succ n) s)
    have hn' := Nat.le_mul_of_pos_right ((n+1)^s) hn
    nlinarith

private theorem choose_lower (m w b : ℕ) (fit : (w+1)*b ≤ m) :
    w^b ≤ m.choose b := by
  apply Nat.le_of_mul_le_mul_left (c := b.factorial) _ b.factorial_pos
  calc
    _ ≤ _ := Nat.mul_le_mul_right (w^b) (Nat.factorial_le_pow b)
    _ = (b*w)^b := (Nat.mul_pow ..).symm
    _ ≤ (m+1-b)^b := Nat.pow_le_pow_left (by rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm w b] at fit; omega) b
    _ ≤ _ := Nat.pow_sub_le_descFactorial m b
    _ = _ := Nat.descFactorial_eq_factorial_mul_choose .. 

/-- A dense target below the 3/5 scale. Any exact root must at once be
large and have few three-quarter-full windows in every direction. -/
theorem scale {p : ℕ} [NeZero p] (t : ℕ) (ht : 4 ≤ t)
    (low : t^24 ≤ p) (high : p ≤ 2*t^24) :
    ∃ T : Finset (ZMod p), T.card ≤ 8*t^14 ∧
      ∀ A : Finset (ZMod p), A+A = Tᶜ →
        t^14 ≤ A.card ∧ ∀ d : (ZMod p)ˣ,
          (denseStarts A d (t^4)).card < 32768*t^13*⌈log (((4*p)^2:ℕ):ℝ)⌉₊^2 := by
  let L := ⌈log (((4*p)^2:ℕ):ℝ)⌉₊
  have htp : 0 < t := by omega
  have pge (a : ℕ) : 4^a ≤ t^a := Nat.pow_le_pow_left ht _
  have space : 8*t^4 ≤ p := by
    apply le_trans _ low
    calc
      _ ≤ t^20*t^4 := Nat.mul_le_mul_right _ (by have := pge 20; norm_num at this; omega)
      _ = _ := by ring
  have hlarge : (1:ℝ) < (((4*p)^2:ℕ):ℝ) := by
    exact_mod_cast (show 1 < (4*p)^2 by have := NeZero.pos p; nlinarith)
  have hL : 0 < L := Nat.ceil_pos.mpr (Real.log_pos hlarge)
  obtain ⟨F,hF,windows⟩ := all_starts (pow_pos htp 4) space (t^3) L
    (pow_pos htp 3) hL (Nat.le_ceil _)
  have hceil : ⌈(p:ℝ)/((t^4:ℕ)*((t^3:ℕ):ℝ)^2)⌉₊ ≤ 2*t^14 := by
    apply Nat.ceil_le.mpr
    apply (div_le_iff₀ (by positivity)).mpr
    exact_mod_cast (show p ≤ 2*t^14*(t^4*(t^3)^2) by
      rw [show 2*t^14*(t^4*(t^3)^2)=2*t^24 by ring]; exact high)
  have hf : F.card ≤ 4*t^14 := by omega
  have fit : (t^7+1)*(4*t^14) ≤ p-F.card := by
    have h7 : 0 < t^7 := pow_pos htp _
    have h3 : 64 ≤ t^3 := by simpa using pge 3
    have step : 4*t^7+8 ≤ t^10 := by
      rw [show t^10=t^7*t^3 by ring]
      nlinarith [Nat.mul_le_mul_left (t^7) h3]
    have comp : 4*t^14 + (t^7+1)*(4*t^14) ≤ p := by
      apply le_trans _ low
      calc
        _ = (4*t^7+8)*t^14 := by ring
        _ ≤ t^10*t^14 := Nat.mul_le_mul_right _ step
        _ = _ := by ring
    omega
  have entropy : p+1 < (t^7)^4 := by
    have h24 : 0 < t^24 := pow_pos htp _
    have h4 : 4 ≤ t^4 := (by norm_num : 4 ≤ 4^4).trans (pge 4)
    rw [show (t^7)^4=t^24*t^4 by ring]
    nlinarith [Nat.mul_le_mul_left (t^24) h4]
  have more : (∑ i ∈ range (t^14), p.choose i) < (p-F.card).choose (4*t^14) := by
    calc
      _ ≤ (p+1)^(t^14) := sum_small p _ (NeZero.pos p)
      _ < ((t^7)^4)^(t^14) := Nat.pow_lt_pow_left entropy (pow_pos htp _).ne'
      _ = (t^7)^(4*t^14) := (pow_mul ..).symm
      _ ≤ _ := choose_lower _ _ _ fit
  obtain ⟨T,sub,hT,roots⟩ := exclude_small F (t^14) (4*t^14) (by simpa using more)
  refine ⟨T,by omega,fun A hA => ⟨roots A hA,fun d => ?_⟩⟩
  have hd : Disjoint F (A+A) := by
    rw [hA]
    exact Finset.disjoint_left.mpr (fun _ ha hc => (mem_compl.mp hc) (sub ha))
  have H := windows A hd d
  simpa only [show 16*t^4*limit (t^3) L = 32768*t^13*L^2 by
    dsimp [limit,blockSize,height]; ring] using H

theorem every_large_modulus {p : ℕ} [NeZero p] (hp : 64^24 ≤ p) :
    ∃ t : ℕ, 64 ≤ t ∧ t^24 ≤ p ∧ p ≤ 2*t^24 ∧
    ∃ T : Finset (ZMod p), T.card ≤ 8*t^14 ∧
      ∀ A : Finset (ZMod p), A+A = Tᶜ →
        t^14 ≤ A.card ∧ ∀ d : (ZMod p)ˣ,
          (denseStarts A d (t^4)).card < 32768*t^13*⌈log (((4*p)^2:ℕ):ℝ)⌉₊^2 := by
  let t := Nat.findGreatest (fun u => u^24 ≤ p) p
  have hy (u : ℕ) : u ≤ u^24 := Nat.le_self_pow (by decide) u
  have ht : 64 ≤ t := Nat.le_findGreatest ((hy _).trans hp) hp
  have low : t^24 ≤ p := Nat.findGreatest_spec (P := fun u => u^24 ≤ p) (m := 0)
    (Nat.zero_le _) (by simp)
  have hh : p < (t+1)^24 := by
    by_contra! hn
    have H : t+1 ≤ t := Nat.le_findGreatest ((hy _).trans hn) hn
    omega
  have ratio := Nat.pow_le_pow_left (show 64*(t+1) ≤ 65*t by omega) 24
  rw [Nat.mul_pow,Nat.mul_pow] at ratio
  have hc : 65^24 ≤ 64^24*2 := by decide
  have hi : p ≤ 2*t^24 := by
    apply Nat.le_of_mul_le_mul_left (c := 64^24) _ (by decide)
    calc
      _ ≤ 64^24*(t+1)^24 := Nat.mul_le_mul_left _ hh.le
      _ ≤ 65^24*t^24 := ratio
      _ ≤ 64^24*2*t^24 := Nat.mul_le_mul_right _ hc
      _ = _ := by ring
  exact ⟨t,ht,low,hi,scale t (by omega) low hi⟩

#print axioms every_large_modulus
end AlonResidual


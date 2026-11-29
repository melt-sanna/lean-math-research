import Sampling
import Mathlib.Data.Nat.Choose.Sum
namespace AxisThreshold
open Finset
noncomputable section
variable (F : Type*) [Field F] [Fintype F]

theorem dense_columns (n : ℕ) (hn : 0 < n) :
    ∃ (r : ℕ) (v : Fin n → Vec F r), r ≤ n ∧ (∀ i, v i ≠ 0) ∧
      (selections F v).Nonempty ∧ 3^n ≤ (n+1)^2 * (2^r*(selections F v).card) := by
  classical
  let w := fun j => 2^j * n.choose j
  obtain ⟨r,hr,hm⟩ := exists_max_image (range (n+1)) w ⟨0,by simp⟩
  have hrn := Nat.le_of_lt_succ (mem_range.mp hr)
  have hrp : 0 < r := by
    by_contra h
    have h0 : r = 0 := by omega
    have := hm 1 (mem_range.mpr (by omega))
    simp [w,h0] at this
    omega
  have hsum : 3^n ≤ (n+1)*w r := calc
    _ = ∑ j ∈ range (n+1), w j := by simpa [w] using (add_pow (2:ℕ) 1 n)
    _ ≤ ∑ _j ∈ range (n+1), w r := sum_le_sum hm
    _ = _ := by simp
  obtain ⟨v,hv⟩ := many_bases F n r
  let u : Fin n → Vec F r := fun i => if v i = 0 then fun _ => 1 else v i
  have hu (i : Fin n) : u i ≠ 0 := by
    by_cases h : v i = 0
    · intro he
      have := congrFun he ⟨0,hrp⟩
      simp [u,h] at this
    · simp [u,h]
  have hsub : selections F v ⊆ selections F u := by
    intro S hS
    obtain ⟨hs,hi⟩ := mem_filter.mp hS
    apply mem_filter.mpr ⟨hs,?_⟩
    have eqs : (fun i : S => u i) = (fun i : S => v i) := by
      funext i
      have hnz : v i ≠ 0 := LinearIndependent.ne_zero i hi
      simp [u,hnz]
    unfold independent
    rw [eqs]
    exact hi
  have hsu := card_le_card hsub
  have hpos := Nat.choose_pos hrn
  have nc : 0 < (selections F u).card := by
    by_contra hc
    have : (selections F v).card = 0 := by omega
    simp [this] at hv
    omega
  refine ⟨r,u,hrn,hu,card_pos.mp nc,hsum.trans ?_⟩
  calc
    (n+1)*w r ≤ (n+1)*(2^r*((r+1)*(selections F v).card)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hv)
    _ ≤ (n+1)*(2^r*((n+1)*(selections F u).card)) := by gcongr
    _ = _ := by ring
end
end AxisThreshold

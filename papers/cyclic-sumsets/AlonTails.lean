import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace AlonTails
open Finset

/-- The contribution of layers above R under the bound t² |P_t| ≤ H. -/
private theorem tail_sum (f : ℕ → ℝ) (R M : ℕ) (hR : 0 < R) (H : ℝ) (hH : 0 ≤ H)
    (bound : ∀ j : ℕ, R ≤ j → f (j+1) ≤ H / ((j+1 : ℕ) : ℝ)^2) :
    (∑ i ∈ range M, f (R+i+1)) ≤ H/(R : ℝ) - H/((R+M : ℕ) : ℝ) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [sum_range_succ]
    have hj : (0 : ℝ) < ↑(R+M) := by exact_mod_cast (show 0 < R+M by omega)
    have hj' : (0 : ℝ) < ↑(R+M)+1 := by positivity
    have hstep : H / (↑(R+M)+1 : ℝ)^2 ≤ H/↑(R+M) - H/(↑(R+M)+1) := by
      field_simp
      nlinarith
    have hb := bound (R+M) (by omega)
    rw [Nat.cast_add_one] at hb
    rw [show R+(M+1)=R+M+1 by omega,Nat.cast_add_one]
    linarith

/-- A count written as the excess over its truncation horizon. -/
private theorem layers (r R M : ℕ) (hm : r ≤ R+M) :
    (↑(r-R) : ℝ) = ∑ i ∈ range M, if R+i+1 ≤ r then (1 : ℝ) else 0 := by
  induction M with
  | zero =>
    have : r-R=0 := by omega
    simp [this]
  | succ M ih =>
    rw [sum_range_succ]
    by_cases h : R+M+1 ≤ r
    · have he : r=R+M+1 := by omega
      subst r
      have hall : ∀ i ∈ range M, R+i+1 ≤ R+M+1 := by
        intro i hi
        have := mem_range.mp hi
        omega
      rw [if_pos (by omega)]
      have he : (∑ i ∈ range M, if R+i+1 ≤ R+M+1 then (1:ℝ) else 0) = ∑ _i ∈ range M, (1:ℝ) :=
        sum_congr rfl (fun i hi => if_pos (hall i hi))
      rw [he]
      simp [Nat.add_assoc]
    · rw [if_neg h,add_zero]
      exact ih (by omega)

/-- The small rectangles control truncated mass while the high layers
are summed with their inverse-square decay. No dyadic pigeonhole loss occurs. -/
theorem mass_bound {α : Type*} (S : Finset α) (r : α → ℕ) (R M : ℕ) (hR : 0 < R)
    (H B : ℝ) (hH : 0 ≤ H) (cap : ∀ x ∈ S, r x ≤ R+M)
    (popular : ∀ j : ℕ, R ≤ j →
      (∑ x ∈ S, if j+1 ≤ r x then (1 : ℝ) else 0) ≤ H / ((j+1 : ℕ) : ℝ)^2)
    (thin : (∑ x ∈ S, (r x : ℝ) / ((r x : ℝ) + R)) ≤ B) :
    (∑ x ∈ S, (r x : ℝ)) ≤ 2*(R : ℝ)*B + H/(R : ℝ) := by
  have hR' : (0 : ℝ) < R := by exact_mod_cast hR
  have hexc : (∑ x ∈ S, (↑(r x-R) : ℝ)) ≤ H/(R : ℝ) := by
    calc
      _ = ∑ x ∈ S, ∑ i ∈ range M, if R+i+1 ≤ r x then (1 : ℝ) else 0 :=
        sum_congr rfl (fun x hx => layers _ _ _ (cap x hx))
      _ = ∑ i ∈ range M, ∑ x ∈ S, if R+i+1 ≤ r x then (1 : ℝ) else 0 := sum_comm
      _ ≤ _ := tail_sum (fun t => ∑ x ∈ S, if t ≤ r x then (1 : ℝ) else 0)
        R M hR H hH popular
      _ ≤ _ := sub_le_self _ (by positivity)
  have hpoint (n : ℕ) : (n : ℝ) ≤ 2*(R : ℝ)*(n/(n+R : ℝ)) + (↑(n-R) : ℝ) := by
    have hd : (0 : ℝ) < (n : ℝ) + R := by positivity
    by_cases h : n ≤ R
    · rw [Nat.sub_eq_zero_of_le h,Nat.cast_zero,add_zero,←mul_div_assoc]
      apply (le_div_iff₀ hd).mpr
      have h' : (n : ℝ) ≤ R := by exact_mod_cast h
      nlinarith [mul_nonneg (show (0:ℝ) ≤ n by positivity) (sub_nonneg.mpr h')]
    · have h' : (R : ℝ) ≤ n := by exact_mod_cast (show R ≤ n by omega)
      rw [Nat.cast_sub (by omega : R ≤ n),←mul_div_assoc]
      have hh : (R : ℝ) ≤ 2*R*n/(n+R) := (le_div_iff₀ hd).mpr
        (by nlinarith [mul_nonneg hR'.le (sub_nonneg.mpr h')])
      linarith
  calc
    _ ≤ ∑ x ∈ S, (2*(R : ℝ)*((r x : ℝ)/((r x : ℝ)+R)) + (↑(r x-R) : ℝ)) :=
      sum_le_sum fun x _ => hpoint (r x)
    _ = _ := by rw [sum_add_distrib,←mul_sum]
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left thin (by positivity)) hexc

#print axioms mass_bound

end AlonTails

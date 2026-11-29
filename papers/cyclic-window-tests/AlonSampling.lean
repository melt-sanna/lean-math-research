import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Finset Real
namespace AlonSampling

/-- One step of exponential weighting for uniformly bounded errors. -/
private theorem exp_quadratic {t d : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) (hd : |d| ≤ 1) :
    exp (t*d) ≤ 1+t*d+t^2 := by
  have hab : |t*d| ≤ t := by simpa [abs_mul,abs_of_nonneg ht] using
    (mul_le_mul_of_nonneg_left hd ht)
  have h := Real.abs_exp_sub_one_sub_id_le (hab.trans ht')
  have h' := (abs_le.mp h).2
  nlinarith [sq_abs (t*d),mul_nonneg (sub_nonneg.mpr hab) (show 0 ≤ t+|t*d| by positivity)]

/-- A finite dictionary of functions can be sampled deterministically.
For each nonnegative weighting of the coordinates at least one available
increment must have nonpositive weighted mean. -/
theorem potential {X J : Type*} [Fintype X] (d : J → X → ℝ)
    (bounded : ∀ j x, |d j x| ≤ 1)
    (step : ∀ W : X → ℝ, (∀ x, 0 ≤ W x) → ∃ j, (∑ x, W x*d j x) ≤ 0)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) (m : ℕ) :
    ∃ f : Fin m → J, (∑ x : X, exp (t*∑ i, d (f i) x)) ≤
      (Fintype.card X:ℝ)*exp ((m:ℝ)*t^2) := by
  induction m with
  | zero => exact ⟨Fin.elim0,by simp⟩
  | succ m ih =>
    obtain ⟨f,hf⟩ := ih
    let W (x : X) := exp (t*∑ i, d (f i) x)
    obtain ⟨j,hj⟩ := step W (fun _ => (exp_pos _).le)
    refine ⟨Fin.cons j f,?_⟩
    calc
      _ = ∑ x : X, W x*exp (t*d j x) := by
        apply sum_congr rfl
        intro x _
        rw [Fin.sum_univ_succ]
        simp only [Fin.cons_zero,Fin.cons_succ,mul_add,exp_add,W,mul_comm]
      _ ≤ ∑ x : X, W x*(1+t*d j x+t^2) := sum_le_sum fun x _ =>
        mul_le_mul_of_nonneg_left (exp_quadratic ht ht' (bounded j x)) (exp_pos _).le
      _ = (∑ x : X, W x)*(1+t^2)+t*∑ x : X, W x*d j x := by
        rw [sum_mul,mul_sum,←sum_add_distrib]
        exact sum_congr rfl (fun _ _ => by ring)
      _ ≤ (∑ x : X, W x)*exp (t^2) := by
        have h1 := mul_nonpos_of_nonneg_of_nonpos ht hj
        have h2 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (t^2))
          (show 0 ≤ ∑ x : X, W x from sum_nonneg (fun _ _ => (exp_pos _).le))
        linarith
      _ ≤ ((Fintype.card X:ℝ)*exp ((m:ℝ)*t^2))*exp (t^2) :=
        mul_le_mul_of_nonneg_right hf (exp_pos _).le
      _ = _ := by rw [mul_assoc,←exp_add,Nat.cast_succ,add_mul,one_mul]

/-- Return the upper error at every coordinate rather than its potential. -/
theorem sample_upper {X J : Type*} [Fintype X] [Nonempty X] (d : J → X → ℝ)
    (bounded : ∀ j x, |d j x| ≤ 1)
    (step : ∀ W : X → ℝ, (∀ x, 0 ≤ W x) → ∃ j, (∑ x, W x*d j x) ≤ 0)
    {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1) (m : ℕ)
    (size : log (Fintype.card X) ≤ (m:ℝ)*t^2) :
    ∃ f : Fin m → J, ∀ x, (∑ i, d (f i) x) ≤ 2*(m:ℝ)*t := by
  obtain ⟨f,hf⟩ := potential d bounded step ht.le ht' m
  refine ⟨f, fun x => ?_⟩
  have hcard : (0:ℝ) < Fintype.card X := by exact_mod_cast Fintype.card_pos
  have hle := single_le_sum (s := (univ : Finset X))
    (f := fun y => exp (t*∑ i, d (f i) y)) (fun i _ => (exp_pos _).le) (mem_univ x)
  have H := hle.trans hf
  rw [←exp_log hcard,←exp_add,exp_le_exp] at H
  nlinarith

#print axioms sample_upper
private theorem weighted_step {X J : Type*} [Fintype X] [Fintype J]
    (d : J → X → ℝ) (w : J → ℝ) (hw : ∀ j, 0 ≤ w j) (hw1 : ∑ j, w j=1)
    (center : ∀ x, ∑ j, w j*d j x=0) (W : X → ℝ) :
    ∃ j, (∑ x, W x*d j x) ≤ 0 := by
  have total : ∑ j, w j*(∑ x, W x*d j x) = 0 := by
    simp_rw [mul_sum]
    rw [sum_comm]
    apply sum_eq_zero
    intro x _
    calc
      _ = W x*(∑ j, w j*d j x) := by rw [mul_sum]; exact sum_congr rfl (fun _ _ => by ring)
      _ = 0 := by rw [center,mul_zero]
  have hpos : ∃ j, 0 < w j := by
    by_contra! h
    have hh := sum_nonpos (s := (univ:Finset J)) (fun j _ => h j)
    linarith
  obtain ⟨j,hj⟩ := hpos
  by_contra! h
  have H := sum_pos' (s := (univ:Finset J)) (fun i _ => mul_nonneg (hw i) (h i).le)
    ⟨j,mem_univ _,mul_pos hj (h j)⟩
  linarith

/-- Both signs of every coordinate use the same selected dictionary entries. -/
theorem sample_centered {X J : Type*} [Fintype X] [Nonempty X] [Fintype J]
    (d : J → X → ℝ) (w : J → ℝ) (hw : ∀ j, 0 ≤ w j) (hw1 : ∑ j, w j=1)
    (center : ∀ x, ∑ j, w j*d j x=0) (bounded : ∀ j x, |d j x| ≤ 1)
    {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1) (m : ℕ)
    (size : log (2*(Fintype.card X:ℝ)) ≤ (m:ℝ)*t^2) :
    ∃ f : Fin m → J, ∀ x, |∑ i, d (f i) x| ≤ 2*(m:ℝ)*t := by
  let ds (j : J) (x : Bool × X) := if x.1 then d j x.2 else -d j x.2
  have hbound (j : J) (x : Bool × X) : |ds j x| ≤ 1 := by
    rcases x with ⟨_ | _,x⟩ <;> simp [ds,bounded]
  have hzero (x : Bool × X) : ∑ j, w j*ds j x=0 := by
    rcases x with ⟨_ | _,x⟩ <;> simp [ds,mul_neg,center]
  obtain ⟨f,hf⟩ := sample_upper ds hbound (fun W _ => weighted_step ds w hw hw1 hzero W)
    ht ht' m (by simpa using size)
  refine ⟨f,fun x => abs_le.mpr ⟨?_,?_⟩⟩
  · have H := hf (false,x)
    simp only [ds,Bool.false_eq_true,if_false,sum_neg_distrib] at H
    linarith
  · simpa [ds] using hf (true,x)

#print axioms sample_centered
end AlonSampling

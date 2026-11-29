import ExceptionalScales
import Mathlib.Data.Nat.Log

open Finset Classical Filter Real
open scoped Topology
namespace EgyptianWindow.AffineCRT

noncomputable def exceptionalReciprocal (M : ℕ) : ℝ :=
  if offendingSequence M then 1/(M:ℝ) else 0

private theorem reciprocal_nonneg (M : ℕ) : 0≤exceptionalReciprocal M := by
  unfold exceptionalReciprocal; split <;> positivity

private theorem dyadic_mass (n : ℕ) :
    ∑ M ∈ range (2^n), exceptionalReciprocal M ≤ ((initialSet offendingBlock n).card:ℝ) := by
  classical
  induction n with
  | zero => simp [initialSet,exceptionalReciprocal]
  | succ n ih =>
    have tp : 0<(2:ℕ)^n := by positivity
    have upper (i : ℕ) : exceptionalReciprocal (2^n+i) ≤ 1/((2^n:ℕ):ℝ) := by
      unfold exceptionalReciprocal; split
      · exact div_le_div_of_nonneg_left zero_le_one (by exact_mod_cast tp)
          (by exact_mod_cast (Nat.le_add_right (2^n) i))
      · positivity
    rw [pow_succ,Nat.mul_two,sum_range_add]
    by_cases mark : offendingBlock n
    · have block : (∑ i ∈ range (2^n), exceptionalReciprocal (2^n+i)) ≤ 1 := by
        apply (sum_le_sum (s := range (2^n)) (fun i _ => upper i)).trans
        simp
      have count : (initialSet offendingBlock (n+1)).card=(initialSet offendingBlock n).card+1 := by
        simp [initialSet,range_add_one,filter_insert,mark,card_insert_of_notMem]
      rw [count,Nat.cast_add,Nat.cast_one]
      exact add_le_add ih block
    · have empty (i) (hi : i ∈ range (2^n)) : exceptionalReciprocal (2^n+i)=0 := by
        apply if_neg
        intro off
        exact mark ⟨_,Nat.le_add_right ..,by rw [pow_succ,Nat.mul_two]; have := mem_range.mp hi; omega,off⟩
      rw [sum_eq_zero empty,add_zero]
      simpa [initialSet,range_add_one,filter_insert,mark] using ih

/-- The usual logarithmic density of counterexample maximum denominators
in Erdős 287 exists and equals zero. -/
theorem exceptional_maxima_log_density :
    Tendsto (fun X : ℕ => (∑ M ∈ (Icc 1 X).filter offendingSequence, 1/(M:ℝ))/log X)
      atTop (𝓝 0) := by
  classical
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have log2p : 0<log (2:ℝ) := log_pos (by norm_num)
  obtain ⟨d,hd⟩ := exists_nat_gt (2/(ε*log 2))
  have surplus := (div_lt_iff₀ (mul_pos he log2p)).mp hd
  have dp : (0:ℝ)<d := lt_trans (by positivity) hd
  obtain ⟨B,law⟩ := exceptional_scales_sparse d
  filter_upwards [eventually_ge_atTop (2^(max B 1):ℕ)] with X hx
  have X2 : 2≤X := (show 2^(1:ℕ)≤2^(max B 1) from Nat.pow_le_pow_right (by decide) (le_max_right ..)).trans hx
  have XP : (0:ℝ)<X := by exact_mod_cast (by omega : 0<X)
  have lx : 0<log (X:ℝ) := log_pos (by exact_mod_cast (by omega : 1<X))
  let j := Nat.log 2 X
  have jbig : max B 1 ≤ j := (Nat.le_log_iff_pow_le (by decide : 1<(2:ℕ)) (by omega)).mpr hx
  have jp : (1:ℝ)≤j := by exact_mod_cast (le_max_right B 1).trans jbig
  have xy := Nat.lt_pow_succ_log_self (by decide : 1<(2:ℕ)) X
  have dominates : (∑ M ∈ (Icc 1 X).filter offendingSequence, 1/(M:ℝ)) ≤
      (∑ M ∈ range (2^(j+1)), exceptionalReciprocal M) := by
    rw [sum_filter]
    apply sum_le_sum_of_subset_of_nonneg
    · intro M hM; exact mem_range.mpr ((mem_Icc.mp hM).2.trans_lt xy)
    · intro M _ _; exact reciprocal_nonneg M
  have mass := dominates.trans (dyadic_mass (j+1))
  have sparse := law (j+1) (by omega) 0
  have ub : (d:ℝ)*(initialSet offendingBlock (j+1)).card < (j:ℝ)+1 := by
    exact_mod_cast (by simpa only [zero_add] using sparse : d*(initialSet offendingBlock (j+1)).card < j+1)
  have powle : (2:ℝ)^j ≤ (X:ℝ) := by exact_mod_cast Nat.pow_log_le_self 2 (by omega : X≠0)
  have lj := log_le_log (by positivity) powle
  rw [log_pow] at lj
  have nn : 0 ≤ (∑ M ∈ (Icc 1 X).filter offendingSequence, 1/(M:ℝ))/log X := by positivity
  rw [Real.dist_eq,sub_zero,abs_of_nonneg nn,div_lt_iff₀ lx]
  have scaled := mul_le_mul_of_nonneg_left mass dp.le
  have limit := mul_le_mul_of_nonneg_left lj (mul_nonneg dp.le he.le)
  have growth := mul_lt_mul_of_pos_right surplus (zero_lt_one.trans_le jp)
  apply (mul_lt_mul_iff_right₀ dp).mp
  linarith only [scaled,ub,limit,growth,jp]

#print axioms exceptional_maxima_log_density
end EgyptianWindow.AffineCRT

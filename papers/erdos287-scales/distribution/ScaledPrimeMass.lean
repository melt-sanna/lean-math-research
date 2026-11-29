module
public import PrimeGapsTheory.NumberTheory.DyadicPNT

@[expose] public section

open Real
namespace EgyptianWindow.AffineCRT

/-- All slopes have the same leading prime mass after the totient
normalization. The second-order constant is explicit in the fixed slope. -/
theorem normalized_prime_mass :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ N₀ : ℕ, ∀ m N : ℕ, 0<m → N₀≤N →
      |(Nat.primeCountingIoc (m*N) (2*(m*N)) : ℝ)/m - (N:ℝ)/log N| ≤
        (C+log m)*N / (log N)^2 := by
  obtain ⟨C,Z,h⟩ := PNT.primeCountingIoc_self_two_mul
  refine ⟨|C|,abs_nonneg _,max Z 2,?_⟩
  intro m N hm hn
  have z := (le_max_left Z 2).trans hn
  have n := (le_max_right Z 2).trans hn
  have mn : N≤m*N := by simpa using Nat.mul_le_mul_right N hm
  have mp : (0:ℝ)<m := by exact_mod_cast hm
  have np : (0:ℝ)<N := by exact_mod_cast (by omega : 0<N)
  have lp : 0<log (N:ℝ) := log_pos (by exact_mod_cast (by omega : 1<N))
  have ml : 0≤log (m:ℝ) := log_nonneg (by exact_mod_cast hm)
  have logs : log ((m*N:ℕ):ℝ) = log m + log N := by
    rw [Nat.cast_mul,log_mul mp.ne' np.ne']
  have lsum : 0<log (m:ℝ)+log N := by linarith
  have base := h (m*N) (z.trans mn)
  rw [logs,Nat.cast_mul] at base
  have ae : |(Nat.primeCountingIoc (m*N) (2*(m*N)) : ℝ)/m -
      (N:ℝ)/(log m + log N)| ≤ |C| * N / (log N)^2 := by
    rw [show (N:ℝ)/(log m + log N) = ((m:ℝ)*N/(log m+log N))/m by field_simp,
      ← sub_div,abs_div,abs_of_pos mp,div_le_iff₀ mp]
    apply base.trans
    calc C*((m:ℝ)*N)/(log m+log N)^2 ≤ |C| * ((m:ℝ)*N)/(log N)^2 := by
          apply div_le_div₀ _ _ (sq_pos_of_pos lp) _
          · positivity
          · gcongr; exact le_abs_self _
          · nlinarith [mul_nonneg ml lp.le, sq_nonneg (log (m:ℝ))]
      _ = _ := by ring
  have be : |(N:ℝ)/(log m+log N) - (N:ℝ)/log N| ≤ log m*N/(log N)^2 := by
    have idn : (N:ℝ)/(log m+log N)-N/log N = -(log m*N/((log m+log N)*log N)) := by
      field_simp
      ring
    rw [idn,abs_neg,abs_of_nonneg (by positivity)]
    apply div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos lp)
    nlinarith [mul_nonneg ml lp.le]
  exact (abs_sub_le _ _ _).trans ((add_le_add ae be).trans_eq (by ring))

#print axioms normalized_prime_mass

open Filter
open scoped Topology

/-- The common normalization for every slope, as an actual limit. -/
theorem prime_mass_limit (m : ℕ) (hm : 0<m) :
    Tendsto (fun N : ℕ => ((Nat.primeCountingIoc (m*N) (2*(m*N)):ℝ)/m) /
      ((N:ℝ)/log N)) atTop (𝓝 1) := by
  obtain ⟨C,hC,Z,h⟩ := normalized_prime_mass
  have grow : Tendsto (fun N : ℕ => log (N:ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [eventually_ge_atTop Z,eventually_ge_atTop 2,
    grow.eventually_gt_atTop ((C+log m)/ε)] with N hz hn big
  have np : (0:ℝ)<N := by exact_mod_cast (by omega : 0<N)
  have lp : 0<log (N:ℝ) := log_pos (by exact_mod_cast (by omega : 1<N))
  have denom := div_pos np lp
  rw [Real.dist_eq,div_sub_one denom.ne',abs_div,abs_of_pos denom]
  calc _ ≤ ((C+log m)*N / log N^2)/((N:ℝ)/log N) :=
          div_le_div_of_nonneg_right (h m N hm hz) denom.le
    _ = (C+log m)/log N := by field_simp
    _ < ε := (div_lt_iff₀ lp).mpr (by linarith only [(div_lt_iff₀ hε).mp big])

/-- The multiplier taking one ordinary-translate prime main term to
the corresponding fixed-slope main term tends to one. -/
theorem prime_mass_ratio (m : ℕ) (hm : 0<m) :
    Tendsto (fun N : ℕ => ((Nat.primeCountingIoc (m*N) (2*(m*N)):ℝ)/m) /
      (Nat.primeCountingIoc N (2*N):ℝ)) atTop (𝓝 1) := by
  have one := prime_mass_limit 1 Nat.zero_lt_one
  simp only [one_mul,Nat.cast_one,div_one] at one
  have q := (prime_mass_limit m hm).div one (by norm_num)
  rw [div_one] at q
  apply q.congr'
  filter_upwards [eventually_ge_atTop 2] with N hn
  have np : (0:ℝ)<N := by exact_mod_cast (by omega : 0<N)
  have lp : 0<log (N:ℝ) := log_pos (by exact_mod_cast (by omega : 1<N))
  exact div_div_div_cancel_right₀ (div_pos np lp).ne' _ _

#print axioms prime_mass_ratio
end EgyptianWindow.AffineCRT

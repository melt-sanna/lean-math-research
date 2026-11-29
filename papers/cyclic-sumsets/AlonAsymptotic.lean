import AlonGlobalBound
import Mathlib.Data.Nat.Find
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

open Finset Real Filter
open scoped Pointwise Topology
namespace AlonAsymptotic

/-- The fifth-power version involves only integer arithmetic after the choice
of a logarithm bound. U is the largest integer with U⁵ L² ≤ n. -/
theorem fifth_power {n : ℕ} [NeZero n] (L : ℕ) (hL : 0 < L)
    (hlog : log (4*(n:ℝ)) ≤ L) (large : (65536*L^2)^5*L^2 ≤ n) :
    ∃ T : Finset (ZMod n), T.card^5 ≤ 12352^5*n^3*L^4 ∧
      ∀ A : Finset (ZMod n), A+A ≠ Tᶜ := by
  let P (u : ℕ) := u^5*L^2 ≤ n
  let U := Nat.findGreatest P n
  have hy (w : ℕ) : w ≤ w^5*L^2 :=
    (Nat.le_self_pow (by decide : 5 ≠ 0) w).trans (Nat.le_mul_of_pos_right _ (pow_pos hL _))
  have hUlarge : 65536*L^2 ≤ U := Nat.le_findGreatest ((hy _).trans large) large
  have hU : 0 < U := (by positivity : 0 < 65536*L^2).trans_le hUlarge
  have low : U^5*L^2 ≤ n := Nat.findGreatest_spec (P := P) (m := 0) (Nat.zero_le n) (by simp [P])
  have high : n < (U+1)^5*L^2 := by
    by_contra! HH
    have h : U+1 ≤ U := Nat.le_findGreatest ((hy _).trans HH) HH
    omega
  have hu2 : U+1 ≤ 2*U := by omega
  have ncap : n+1 ≤ 32*U^5*L^2 := by
    calc
      _ ≤ _ := high
      _ ≤ (2*U)^5*L^2 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hu2 5)
      _ = _ := by ring
  have hh : 32*L^2 < U := by
    have := pow_pos hL 2
    omega
  have entropy : n+1 < U^6 := ncap.trans_lt (by
    calc
      _ = U^5*(32*L^2) := by ring
      _ < U^5*U := Nat.mul_lt_mul_of_pos_left hh (pow_pos hU _)
      _ = _ := by ring)
  have ceiling : ⌈(n:ℝ)/(U:ℝ)^2⌉₊ ≤ 32*U^3*L^2 := by
    apply Nat.ceil_le.mpr
    apply (div_le_iff₀ (by positivity)).mpr
    exact_mod_cast (show n ≤ (32*U^3*L^2)*U^2 by
      rw [show 32*U^3*L^2*U^2=32*U^5*L^2 by ring]; omega)
  have hs : AlonGlobalBound.limit U L = 2048*U^3*L^2 := by
    unfold AlonGlobalBound.limit AlonGlobalBound.blockSize AlonGlobalBound.height
    ring
  have hu0 : 65536 ≤ U := by
    have := pow_pos hL 2
    omega
  have hquad : 64+24576*U ≤ U^2 := by
    nlinarith [Nat.mul_le_mul_right U hu0]
  have space : 2*⌈(n:ℝ)/(U:ℝ)^2⌉₊ + (U+1)*(6*AlonGlobalBound.limit U L) ≤ n := by
    rw [hs]
    calc
      _ ≤ 2*(32*U^3*L^2)+(2*U)*(6*(2048*U^3*L^2)) :=
        Nat.add_le_add (Nat.mul_le_mul_left _ ceiling) (Nat.mul_le_mul_right _ hu2)
      _ = (64+24576*U)*(U^3*L^2) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ hquad
      _ = U^5*L^2 := by ring
      _ ≤ _ := low
  obtain ⟨T,hT,nt⟩ := AlonGlobalBound.finite_obstruction U L hU hL hlog entropy space
  rw [hs] at hT
  have hTc : T.card ≤ 12352*U^3*L^2 := by
    calc
      _ ≤ _ := hT
      _ ≤ 2*(32*U^3*L^2)+6*(2048*U^3*L^2) := Nat.add_le_add_right (Nat.mul_le_mul_left _ ceiling) _
      _ = _ := by ring
  refine ⟨T,?_,nt⟩
  calc
    _ ≤ _ := Nat.pow_le_pow_left hTc 5
    _ = 12352^5*(U^5*L^2)^3*L^4 := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left low 3))

#print axioms fifth_power
/-- For every sufficiently large modulus, there is a non-self-sumset whose
complement has at most C n^(3/5) (log n)^(4/5) elements. -/
theorem logarithmic_refinement :
    ∀ᶠ n : ℕ in atTop, ∃ T : Finset (ZMod n),
      (T.card:ℝ) ≤ 37056*(n:ℝ)^(3/5:ℝ)*(log (n:ℝ))^(4/5:ℝ) ∧
      ∀ A : Set (ZMod n), A+A ≠ (T : Set (ZMod n))ᶜ := by
  let c : ℝ := 1 / (65536^5 * 3^12)
  have hc : 0 < c := by dsimp [c]; positivity
  have hg := (isLittleO_log_rpow_rpow_atTop (12:ℝ) (s := 1) (by norm_num)).bound hc
  have hnat : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hg' := hnat.eventually hg
  have hlog := (Real.tendsto_log_atTop.comp hnat).eventually_ge_atTop (1:ℝ)
  filter_upwards [hg',hlog,eventually_ge_atTop (4:ℕ)] with n hG hlogn hn
  change 1 ≤ log (n:ℝ) at hlogn
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  haveI : NeZero n := ⟨by omega⟩
  have hln : 0 ≤ log (n:ℝ) := by linarith
  change ‖(log (n:ℝ))^(12:ℝ)‖ ≤ c * ‖(n:ℝ)^(1:ℝ)‖ at hG
  rw [show (12:ℝ) = ((12:ℕ):ℝ) by norm_num,Real.rpow_natCast,Real.rpow_one,
    Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hln _), Real.norm_eq_abs,abs_of_pos hn'] at hG
  let L := ⌈log (4*(n:ℝ))⌉₊
  have hx : log (4*(n:ℝ)) ≤ (L:ℝ) := Nat.le_ceil _
  have h4 : log (4:ℝ) ≤ log n := Real.log_le_log (by norm_num) (by exact_mod_cast hn)
  have h40 : 0 ≤ log (4:ℝ) := Real.log_nonneg (by norm_num)
  have hlogeq : log (4*(n:ℝ)) = log 4 + log n := Real.log_mul (by norm_num) hn'.ne'
  have hlogpos : 0 < log (4*(n:ℝ)) := by linarith
  have hL : 0 < L := Nat.ceil_pos.mpr hlogpos
  have hLcap : (L:ℝ) ≤ 3*log n := by
    have H := Nat.ceil_lt_add_one hlogpos.le
    change (L:ℝ) < log (4*(n:ℝ))+1 at H
    linarith
  have large : (65536*L^2)^5*L^2 ≤ n := by
    have H : (65536:ℝ)^5*3^12*(log (n:ℝ))^12 ≤ n := by
      dsimp [c] at hG
      linarith
    have HH := pow_le_pow_left₀ (Nat.cast_nonneg L : (0:ℝ)≤L) hLcap 12
    have HH' := mul_le_mul_of_nonneg_left HH (by positivity : (0:ℝ) ≤ 65536^5)
    rw [mul_pow] at HH'
    exact_mod_cast (show ((65536:ℝ)*(L:ℝ)^2)^5*(L:ℝ)^2 ≤ n by nlinarith)
  obtain ⟨T,cardT,nt⟩ := fifth_power L hL hx large
  refine ⟨T,?_,?_⟩
  · have hcard : (T.card:ℝ)^5 ≤ (12352:ℝ)^5*(n:ℝ)^3*(L:ℝ)^4 := by exact_mod_cast cardT
    have H4 := pow_le_pow_left₀ (Nat.cast_nonneg L : (0:ℝ)≤L) hLcap 4
    have Hp := hcard.trans (mul_le_mul_of_nonneg_left H4 (by positivity))
    have n3 : ((n:ℝ)^(3/5:ℝ))^5=(n:ℝ)^3 := by
      rw [←Real.rpow_mul_natCast hn'.le]; norm_num
    have l4 : ((log (n:ℝ))^(4/5:ℝ))^5=(log (n:ℝ))^4 := by
      rw [←Real.rpow_mul_natCast hln]; norm_num
    apply le_of_pow_le_pow_left₀ (n := 5) (by decide) (by positivity)
    rw [mul_pow,mul_pow,n3,l4]
    calc
      _ ≤ _ := Hp
      _ ≤ _ := by
        rw [mul_pow]
        nlinarith [mul_nonneg (pow_nonneg hn'.le 3) (pow_nonneg hln 4)]
  · classical
    intro A he
    apply nt A.toFinset
    apply Finset.coe_injective
    simpa using he

#print axioms logarithmic_refinement
end AlonAsymptotic

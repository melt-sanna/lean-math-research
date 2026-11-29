import RoundStep
namespace Nibble
open Real RoundStep

/-- A convenient sufficient numerical condition for each round. -/
theorem numericRound {C : ℕ} {D D' z z' u n K : ℝ}
    (hK : 1 ≤ K) (hD : 2^50*K^3*((C:ℝ)+1) ≤ D)
    (hz : 2^55*D^2 ≤ z) (hu : 0 < u)
    (nextD : D/2+D/(4*K) ≤ D') (nextZ : z' ≤ z/4-z/(8*K))
    (tail : (2*n)*exp (-(64*K)) ≤ 1/2) :
    Budget C D D' z z' u (u/2^40) (1/(8*D)) (64*K) (D/(16*K)) (1/(8*K)) n := by
  have Kpos : 0 < K := by linarith
  have K2 : 1 ≤ K^2 := one_le_pow₀ hK
  have K3 : 1 ≤ K^3 := one_le_pow₀ hK
  have cpos : (0:ℝ) ≤ C := by positivity
  have cle : (1:ℝ) ≤ C+1 := by linarith
  have base := mul_le_mul_of_nonneg_left cle (show 0 ≤ 2^50*K^3 by positivity)
  have bigK : 2^50*K^3 ≤ D := by simpa using base.trans hD
  have D1 : 1 ≤ D := by nlinarith only [bigK,K3]
  have Dpos : 0 < D := by linarith
  have zpos : 0 < z := (by positivity : (0:ℝ) < 2^55*D^2).trans_le hz

  have CK : 2^50*((C:ℝ)+1) ≤ D := by
    nlinarith only [hD,mul_le_mul_of_nonneg_right K3 (zero_le_one.trans cle)]
  have rr : 1/(8*D) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  have r0 : 0 < 1/(8*D) := by positivity
  have qK : K^2 ≤ K^3 := by nlinarith only [mul_le_mul_of_nonneg_right hK (sq_nonneg K)]
  have ε₁ : 2*(64*K)*(C+1) ≤ D/(16*K) := by
    apply (le_div_iff₀ (by positivity)).mpr
    nlinarith only [hD,mul_le_mul_of_nonneg_right qK (zero_le_one.trans cle),
      mul_nonneg (sq_nonneg K) (zero_le_one.trans cle)]
  have ε₂ : 16*(64*K)*(C+1)*D ≤ (D/(16*K))^2 := by
    rw [div_pow,le_div_iff₀ (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_right hD Dpos.le,
      mul_nonneg (mul_nonneg (pow_nonneg Kpos.le 3) (zero_le_one.trans cle)) Dpos.le]
  have matchBig : 2^20*K^3*D ≤ z := by
    nlinarith only [hz,mul_le_mul_of_nonneg_right bigK Dpos.le,sq_nonneg D]
  have mk₂ := mul_le_mul_of_nonneg_right qK Dpos.le
  have mk₃ := mul_le_mul_of_nonneg_left D1 (pow_nonneg Kpos.le 3)
  have mk₄ := mul_le_mul_of_nonneg_right qK (show (0:ℝ) ≤ 1 by norm_num)
  have zm₁ : 2*(64*K)*(D+1) ≤ 1/(8*K)*z := by
    rw [one_div_mul_eq_div,le_div_iff₀ (by positivity)]
    nlinarith only [matchBig,mk₂,mk₃,mk₄,mul_nonneg (pow_nonneg Kpos.le 3) Dpos.le]
  have zm₂ : 16*(64*K)*(D+1) ≤ (1/(8*K))^2*z := by
    rw [div_pow,one_pow,one_div_mul_eq_div,le_div_iff₀ (by positivity)]
    nlinarith only [matchBig,mk₃,mul_nonneg (pow_nonneg Kpos.le 3) Dpos.le]
  have lin : D/(2*(1-1/(8*D))) ≤ D/2+1 := by
    apply (div_le_iff₀ (by linarith : 0 < 2*(1-1/(8*D)))).mpr
    field_simp
    nlinarith only [D1]
  have margin : 1+D/(16*K) ≤ D/(4*K) := by
    field_simp
    nlinarith only [bigK,mul_le_mul_of_nonneg_right K2 Kpos.le,Kpos]
  have miss₁ : 2/(z*(1/(8*D))^2) ≤ 1/2^44 := by
    field_simp
    nlinarith only [hz,sq_nonneg D]
  have miss₂ : 8*(1/(8*D))*C ≤ 1/2^44 := by
    field_simp
    nlinarith only [CK,cpos]
  refine ⟨Dpos.le,zpos,by positivity,r0,rr,?_,?_,by positivity,by positivity,by positivity,
    ε₁,ε₂,zm₁,zm₂,by linarith,?_,?_,tail,?_⟩
  · field_simp; linarith
  · field_simp; linarith
  · rw [sub_mul,one_div_mul_eq_div,one_div_mul_eq_div]
    exact nextZ
  · apply (div_le_iff₀ (by positivity)).mpr
    linarith
  · have h := mul_le_mul_of_nonneg_right (add_le_add miss₁ miss₂) hu.le
    nlinarith only [h,hu]

#print axioms numericRound
end Nibble

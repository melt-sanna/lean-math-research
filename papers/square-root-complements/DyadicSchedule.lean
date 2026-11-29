import NumericRound
namespace Nibble
open RoundStep Real

noncomputable section
def scale (d : ℝ) (i : ℕ) := d/(2:ℝ)^i
def degrees (d K : ℝ) (i : ℕ) := scale d i * (1 + (i:ℝ)/K)
def reserves (d K : ℝ) (i : ℕ) := 2^64 * (scale d i)^2 * (2-(i:ℝ)/K)
def requests (n : ℝ) (i : ℕ) := n/((2:ℝ)^40)^i

/-- Numerical hypotheses for a dyadic interval of group orders. -/
theorem schedule (C : ℕ) (k : ℕ) (d n : ℝ) (hk : 1 ≤ k) (dn : 0 < d) (nn : 0 < n)
    (floorD : 2^50*(k:ℝ)^3*(C+1) ≤ scale d k)
    (tail : (2*n)*exp (-(64*(k:ℝ))) ≤ 1/2) (i : ℕ) (hi : i < k) :
    Budget C (degrees d k i) (degrees d k (i+1)) (reserves d k i) (reserves d k (i+1))
      (requests n i) (requests n (i+1)) (1/(8*degrees d k i)) (64*k)
      (degrees d k i/(16*k)) (1/(8*k)) n := by
  have hK : (1:ℝ) ≤ k := by exact_mod_cast hk
  have Kpos : (0:ℝ) < k := by linarith
  have hfrac : (i:ℝ)/(k:ℝ) ≤ 1 := (div_le_one Kpos).mpr (by exact_mod_cast hi.le)
  have frac0 : 0 ≤ (i:ℝ)/(k:ℝ) := by positivity
  let x := scale d i
  have xpos : 0 < x := by dsimp [x,scale]; positivity
  have hxf : scale d k ≤ x := by
    apply div_le_div_of_nonneg_left dn.le (by positivity)
    exact pow_le_pow_right₀ (by norm_num) hi.le
  have stepX : scale d (i+1) = x/2 := by simp [x,scale,pow_succ,div_div]
  have hlo : x ≤ degrees d k i := by
    dsimp only [degrees]; change x ≤ x*(1+_)
    nlinarith only [mul_nonneg xpos.le frac0]
  have hbig : 2^55*(degrees d k i)^2 ≤ reserves d k i := by
    have hhi : degrees d k i ≤ 2*x := by
      change x*(1+_) ≤ 2*x
      nlinarith only [mul_le_mul_of_nonneg_left hfrac xpos.le]
    have hh := pow_le_pow_left₀ (xpos.le.trans hlo) hhi 2
    change _ ≤ 2^64*x^2*(2-_)
    nlinarith only [hh,mul_le_mul_of_nonneg_left hfrac (sq_nonneg x),sq_nonneg x]
  have stepD : degrees d k i/2 + degrees d k i/(4*k) ≤ degrees d k (i+1) := by
    unfold degrees
    rw [stepX]
    change x*(1+_)/2 + x*(1+_)/(4*k) ≤ x/2*(1+_)
    push_cast
    field_simp
    nlinarith only [show (i:ℝ) ≤ k by exact_mod_cast hi.le]
  have stepZ : reserves d k (i+1) ≤ reserves d k i/4 - reserves d k i/(8*k) := by
    unfold reserves
    rw [stepX]
    change 2^64*(x/2)^2*(2-_) ≤ 2^64*x^2*(2-_)/4 - 2^64*x^2*(2-_)/(8*k)
    push_cast
    field_simp
    nlinarith only [mul_nonneg (sq_nonneg x) (show (0:ℝ) ≤ i by positivity)]
  have stepU : requests n (i+1) = requests n i/2^40 := by simp [requests,pow_succ,div_div]
  rw [stepU]
  exact numericRound hK ((floorD.trans hxf).trans hlo) hbig
    (by dsimp [requests]; positivity) stepD stepZ tail

#print axioms schedule
end
end Nibble

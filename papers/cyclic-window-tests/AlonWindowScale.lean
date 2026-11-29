import AlonCyclicRows
import Mathlib.Analysis.SpecialFunctions.Pow.Real

open Finset Real AlonCyclicRows
open scoped Pointwise
namespace AlonWindowScale

/-- At width 4 ceil(p^(2/5)), the number of dense windows in any
coprime direction has exponent 11/20. -/
theorem two_fifths {p : ℕ} [NeZero p] (hp : 1024 ≤ p) :
    ∃ F : Finset (ZMod p), F.card ≤ ⌈√(p:ℝ)⌉₊ ∧
      ∀ A : Finset (ZMod p), Disjoint F (A+A) → ∀ d : (ZMod p)ˣ,
        ((denseStarts A d ⌈(p:ℝ)^(2/5:ℝ)⌉₊).card:ℝ) <
          884736*(p:ℝ)^(11/20:ℝ)*(⌈log (((4*p)^2:ℕ):ℝ)⌉₊:ℝ)^2 := by
  let n : ℝ := p
  let w := ⌈n^(2/5:ℝ)⌉₊
  have hn : 0 < n := by dsimp [n]; positivity
  have hlarge : (1024:ℝ) ≤ n := by dsimp [n]; exact_mod_cast hp
  have h10 : (2:ℝ) ≤ n^(1/10:ℝ) := by
    apply le_of_pow_le_pow_left₀ (n := 10) (by decide) (by positivity)
    rw [←Real.rpow_mul_natCast hn.le]
    norm_num
    linarith
  have hprod : n^(2/5:ℝ)*n^(1/10:ℝ) = √n := by
    rw [←Real.rpow_add hn,Real.sqrt_eq_rpow]; norm_num
  have hmin : n^(2/5:ℝ) ≤ w := Nat.le_ceil _
  have hw : 0 < w := Nat.ceil_pos.mpr (by positivity)
  have width : (w:ℝ) ≤ √n := by
    have H := Nat.ceil_lt_add_one (by positivity : 0 ≤ n^(2/5:ℝ))
    have h1 : 1 ≤ n^(2/5:ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
    change (⌈n^(2/5:ℝ)⌉₊:ℝ) ≤ _
    nlinarith [mul_le_mul_of_nonneg_left h10 (by positivity : 0 ≤ n^(2/5:ℝ))]
  obtain ⟨F,hF,H⟩ := square_root_windows (p := p) (by omega) hw width
  refine ⟨F,hF,?_⟩
  intro A hd d
  have hR : √(√n/(w:ℝ)) ≤ n^(1/20:ℝ) := by
    apply le_of_pow_le_pow_left₀ (n := 2) (by decide) (by positivity)
    rw [Real.sq_sqrt (by positivity),←Real.rpow_mul_natCast hn.le]
    norm_num
    apply (div_le_iff₀ (by exact_mod_cast hw)).mpr
    rw [←hprod,mul_comm]
    gcongr
  have hpow : √n*n^(1/20:ℝ) = n^(11/20:ℝ) := by
    rw [Real.sqrt_eq_rpow,←Real.rpow_add hn]; norm_num
  have bound := H A hd d
  apply bound.trans_le
  change 884736*√n*√(√n/(w:ℝ))*_ ≤ 884736*n^(11/20:ℝ)*_
  rw [←hpow,←mul_assoc]
  gcongr

#print axioms two_fifths
end AlonWindowScale

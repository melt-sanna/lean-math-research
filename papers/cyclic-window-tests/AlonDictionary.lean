import AlonSampling
import Mathlib.Analysis.Complex.Norm

open Finset Complex
namespace AlonDictionary

abbrev Code (J : Type*) := J × (Bool × Bool)

noncomputable def entry {J X : Type*} (z : J → X → ℂ) (c : Code J) (x : X) : ℝ :=
  let b := if c.2.1 then -(z c.1 x).im else (z c.1 x).re
  if c.2.2 then 2*b else -(2*b)

private noncomputable def weight {J : Type*} (v : J → ℂ) (M : ℝ) (c : Code J) :=
  let u := if c.2.1 then (v c.1).im else (v c.1).re
  (‖v c.1‖ + (if c.2.2 then u else -u))/(4*M)

private theorem entry_bound {J X : Type*} (z : J → X → ℂ) (hz : ∀ j x, ‖z j x‖ ≤ 1)
    (c : Code J) (x : X) : |entry z c x| ≤ 2 := by
  have h₁ := (Complex.abs_re_le_norm (z c.1 x)).trans (hz c.1 x)
  have h₂ := (Complex.abs_im_le_norm (z c.1 x)).trans (hz c.1 x)
  rcases c with ⟨j,b,e⟩
  cases b <;> cases e <;> simp_all [entry,abs_mul]

private theorem weights_nonneg {J : Type*} (v : J → ℂ) {M : ℝ} (hm : 0 < M) (c : Code J) :
    0 ≤ weight v M c := by
  have h₁ := abs_le.mp (Complex.abs_re_le_norm (v c.1))
  have h₂ := abs_le.mp (Complex.abs_im_le_norm (v c.1))
  rcases c with ⟨j,b,e⟩
  cases b <;> cases e <;> simp only [weight,Bool.false_eq_true,if_false,if_true] <;>
    apply div_nonneg _ (by positivity) <;> dsimp at h₁ h₂ <;> linarith

/-- A complex Fourier expansion of known l¹ norm admits a finite, phase-free
dictionary. Its entries depend only on the underlying characters. -/
theorem approximate {J X : Type*} [Fintype J] [Fintype X] [Nonempty X]
    (z : J → X → ℂ) (hz : ∀ j x, ‖z j x‖ ≤ 1) (v : J → ℂ) (M : ℝ)
    (hM : 0 < M) (norms : ∑ j, ‖v j‖ = M) (u : X → ℝ)
    (recon : ∀ x, ∑ j, ((v j)*(z j x)).re = M*u x)
    (hu : ∀ x, |u x| ≤ 1) {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1) (m : ℕ)
    (size : Real.log (2*(Fintype.card X:ℝ)) ≤ (m:ℝ)*t^2) :
    ∃ f : Fin m → Code J, ∀ x, |(∑ i, entry z (f i) x) - m*u x| ≤ 8*(m:ℝ)*t := by
  let w := weight v M
  have weight_one : ∑ c, w c=1 := by
    rw [Fintype.sum_prod_type]
    calc
      _ = ∑ j, ‖v j‖/M := by
        apply sum_congr rfl
        intro j _
        simp only [Fintype.sum_prod_type,Fintype.sum_bool,w,weight,if_true,Bool.false_eq_true,if_false]
        ring
      _ = _ := by simp only [div_eq_mul_inv,←sum_mul,norms,mul_inv_cancel₀ hM.ne']
  have expected (x : X) : ∑ c, w c*entry z c x=u x := by
    rw [Fintype.sum_prod_type]
    calc
      _ = ∑ j, ((v j)*(z j x)).re/M := by
        apply sum_congr rfl
        intro j _
        simp only [Fintype.sum_prod_type,Fintype.sum_bool,w,weight,entry,if_true,Bool.false_eq_true,
          if_false,Complex.mul_re]
        ring
      _ = _ := by simp only [div_eq_mul_inv,←sum_mul,recon]; field_simp
  let d (c : Code J) (x : X) := (entry z c x-u x)/4
  have h0 (x : X) : ∑ c, w c*d c x=0 := by
    simp only [d,div_eq_mul_inv,←mul_assoc,mul_sub,←sum_mul,sum_sub_distrib,expected,weight_one,
      one_mul,sub_self,zero_mul]
  have bound (c : Code J) (x : X) : |d c x| ≤ 1 := by
    have he := abs_le.mp (entry_bound z hz c x)
    have hx := abs_le.mp (hu x)
    apply abs_le.mpr
    dsimp [d]; constructor <;> linarith
  obtain ⟨f,hf⟩ := AlonSampling.sample_centered d w (weights_nonneg v hM) weight_one h0 bound ht ht' m size
  refine ⟨f,fun x => ?_⟩
  have H := hf x
  simp only [d,div_eq_mul_inv,←sum_mul,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    abs_mul] at H
  norm_num at H
  linarith

#print axioms approximate

end AlonDictionary

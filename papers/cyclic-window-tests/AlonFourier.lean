import AlonDictionary
import AlonRectangles
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

open Finset Complex
open scoped ComplexConjugate Pointwise

namespace AlonFourier
variable {n : ℕ} [NeZero n]

noncomputable def ch (j x : ZMod n) : ℂ := ZMod.stdAddChar (j*x)

private theorem ch_add (j a b : ZMod n) : ch j (a+b) = ch j a*ch j b := by
  simp [ch,mul_add,AddChar.map_add_eq_mul]

private theorem ch_neg (j a : ZMod n) : ch j (-a) = conj (ch j a) := by
  simp only [ch,mul_neg,AddChar.map_neg_eq_inv,ZMod.stdAddChar_apply]
  exact Circle.coe_inv_eq_conj _

private theorem orthogonal (z : ZMod n) :
    (∑ j : ZMod n, ch j z) = if z=0 then (n:ℂ) else 0 := by
  simpa [ch] using AddChar.sum_mulShift z (ZMod.isPrimitive_stdAddChar n)

private theorem pairs (A : Finset (ZMod n)) (f h : ZMod n → ZMod n) (g : ZMod n) :
    (∑ j, (∑ a ∈ A, ch j (f a))*(∑ b ∈ A, ch j (h b))*ch j (-g)) =
      ∑ a ∈ A, ∑ b ∈ A, if f a+h b=g then (n:ℂ) else 0 := by
  calc
    _ = ∑ j : ZMod n, ∑ a ∈ A, ∑ b ∈ A, ch j (f a+h b-g) := by
      apply sum_congr rfl
      intro j _
      rw [sum_mul,sum_mul]
      apply sum_congr rfl
      intro a _
      rw [mul_sum,sum_mul]
      exact sum_congr rfl (fun b _ => by simp [sub_eq_add_neg,ch_add])
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro a _
      rw [sum_comm]
      exact sum_congr rfl (fun b _ => by simp only [orthogonal,sub_eq_zero])

noncomputable def coeff (A : Finset (ZMod n)) (j : ZMod n) := ∑ a ∈ A, ch j a

private theorem coeff_eq (A : Finset (ZMod n)) (j : ZMod n) : coeff A j = ∑ a ∈ A, ch j a := rfl

private theorem inversion (A : Finset (ZMod n)) (g : ZMod n) :
    (∑ j, coeff A j ^ 2*ch j (-g)) = (n:ℂ)*(AlonRectangles.reps A g).card := by
  have H := pairs A id id g
  simp only [id_eq,←sq,←coeff_eq] at H
  rw [H]
  have he (a b : ZMod n) : a+b=g ↔ b=g-a := by
    constructor
    · rintro rfl; simp
    · rintro rfl; simp
  simp only [he,sum_ite_eq',AlonRectangles.reps]
  rw [←sum_filter]
  simp [mul_comm]

private theorem energy (A : Finset (ZMod n)) :
    (∑ j, ‖coeff A j ^ 2‖) = (n:ℝ)*A.card := by
  have H := pairs A id (fun b => -b) 0
  have Hconj (j : ZMod n) : (∑ b ∈ A, ch j (-b)) = conj (coeff A j) := by
    simp [coeff,ch_neg,map_sum]
  have He (a b : ZMod n) : a + -b = 0 ↔ b=a := by rw [←sub_eq_add_neg,sub_eq_zero,eq_comm]
  have hz (j : ZMod n) : ch j 0 = 1 := by simp [ch]
  simp only [id_eq,Hconj,neg_zero,hz,mul_one,←coeff_eq,Complex.mul_conj,He,sum_ite_eq'] at H
  have hval : (∑ j, (↑(normSq (coeff A j)) : ℂ)) = (n:ℂ)*A.card := by
    simpa [mul_comm] using H
  have hr := congrArg Complex.re hval
  simp only [Complex.re_sum,Complex.ofReal_re,Complex.mul_re,Complex.natCast_re,
    Complex.natCast_im,mul_zero,sub_zero] at hr
  simpa only [norm_pow,←Complex.normSq_eq_norm_sq] using hr

noncomputable def codeSet (s t : ℕ) {m : ℕ} (f : Fin m → AlonDictionary.Code (ZMod n)) :
    Finset (ZMod n) := by
  classical
  exact univ.filter (fun g => (m:ℝ)*t ≤ 2*(s:ℝ)*∑ i, AlonDictionary.entry
    (fun j x : ZMod n => ch j (-x)) (f i) g)

noncomputable def family (n s t m : ℕ) [NeZero n] : Finset (Finset (ZMod n)) := by
  classical
  exact univ.image (fun f : Fin m → AlonDictionary.Code (ZMod n) => codeSet s t f)

theorem family_card (s t m : ℕ) : (family n s t m).card ≤ (4*n)^m := by
  classical
  exact card_image_le.trans_eq (by simp [AlonDictionary.Code,mul_comm])

/-- Every fixed threshold of the representation function has a code using
four possible signs and components per frequency, with no phase-net hypothesis. -/
theorem cover_level (A : Finset (ZMod n)) {t m : ℕ} (ht : 0 < t)
    (hta : t ≤ A.card) (hm : 0 < m)
    (size : Real.log (2*(n:ℝ)) ≤ (m:ℝ)*((t:ℝ)/(32*A.card))^2) :
    ∃ D ∈ family n A.card t m, D ⊆ A+A ∧
      ∀ g, t ≤ (AlonRectangles.reps A g).card → g ∈ D := by
  classical
  let z (j x : ZMod n) := ch j (-x)
  let u (x : ZMod n) : ℝ := (AlonRectangles.reps A x).card/A.card
  have hs : 0 < (A.card:ℝ) := by exact_mod_cast (show 0 < A.card by omega)
  have hn : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  have ht' : 0 < (t:ℝ) := by exact_mod_cast ht
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
  have hta' : (t:ℝ) ≤ A.card := by exact_mod_cast hta
  have hz (j x : ZMod n) : ‖z j x‖ ≤ 1 := by simp [z,ch,ZMod.stdAddChar_apply]
  have hu (x : ZMod n) : |u x| ≤ 1 := by
    have hrc : ((AlonRectangles.reps A x).card:ℝ) ≤ A.card := by
      exact_mod_cast card_filter_le A _
    rw [abs_of_nonneg (by dsimp [u]; positivity)]
    exact (div_le_one hs).mpr hrc
  have hr (x : ZMod n) : (∑ j, (coeff A j ^ 2*z j x).re) = ((n:ℝ)*A.card)*u x := by
    have H := congrArg Complex.re (inversion A x)
    simp only [Complex.re_sum,Complex.mul_re,Complex.natCast_re,Complex.natCast_im,
      mul_zero,sub_zero] at H
    rw [show (∑ j, (coeff A j ^ 2*z j x).re) = (n:ℝ)*(AlonRectangles.reps A x).card from H]
    dsimp [u]; field_simp
  let v : ℝ := (t:ℝ)/(32*A.card)
  have hv : 0 < v := by dsimp [v]; positivity
  have hv' : v ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  obtain ⟨f,hf⟩ := AlonDictionary.approximate z hz (fun j => coeff A j ^ 2) _ (mul_pos hn hs)
    (energy A) u hr hu hv hv' m (by simpa [v] using size)
  have delta (g : ZMod n) :
      |A.card*(∑ i, AlonDictionary.entry z (f i) g) -
        (m:ℝ)*(AlonRectangles.reps A g).card| ≤ (m:ℝ)*t/4 := by
    calc
      _ = |(A.card:ℝ)*((∑ i, AlonDictionary.entry z (f i) g)-m*u g)| := by
        congr 1
        dsimp only [u]
        field_simp
      _ = (A.card:ℝ)*|(∑ i, AlonDictionary.entry z (f i) g)-m*u g| := by rw [abs_mul,abs_of_pos hs]
      _ ≤ (A.card:ℝ)*(8*m*v) := mul_le_mul_of_nonneg_left (hf g) hs.le
      _ = _ := by dsimp only [v]; field_simp; ring
  refine ⟨codeSet A.card t f,mem_image.mpr ⟨f,mem_univ _,rfl⟩,?_,?_⟩
  · intro g hg
    have hh := (mem_filter.mp hg).2
    change (m:ℝ)*t ≤ 2*A.card*∑ i, AlonDictionary.entry z (f i) g at hh
    by_contra h
    have he : AlonRectangles.reps A g = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro a ha
      obtain ⟨h₁,h₂⟩ := mem_filter.mp ha
      exact h (mem_add.mpr ⟨a,h₁,g-a,h₂,by simp⟩)
    have H := (abs_le.mp (delta g)).2
    rw [he,card_empty,Nat.cast_zero,mul_zero,sub_zero] at H
    nlinarith [mul_pos hm' ht']
  · intro g hg
    apply mem_filter.mpr ⟨mem_univ _,?_⟩
    change (m:ℝ)*t ≤ 2*A.card*∑ i, AlonDictionary.entry z (f i) g
    have H := (abs_le.mp (delta g)).1
    have ge : (t:ℝ) ≤ (AlonRectangles.reps A g).card := by exact_mod_cast hg
    nlinarith [mul_le_mul_of_nonneg_left ge hm'.le]

#print axioms cover_level
end AlonFourier

import Mathlib.Data.Complex.Basic
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import DiskLamination

namespace DiskLamination
open Polynomial
open scoped Polynomial ComplexConjugate

/-- Coefficients of an ordinary polynomial, extended by zero at negative degrees. -/
def coeffs (p : ℕ[X]) : Seq := fun i => if i<0 then 0 else p.coeff i.toNat

private theorem coeffs_inj {p q : ℕ[X]} (h : coeffs p = coeffs q) : p=q := by
  ext n
  simpa [coeffs] using congrFun h (n:Int)

private theorem cfC (n : ℕ) : coeffs (C n) = con n := by
  funext i
  by_cases hi : i<0
  · simp [coeffs,con,hi,show i≠0 by omega]
  · have he : i.toNat=0 ↔ i=0 := by omega
    simp [coeffs,con,hi,Polynomial.coeff_C,he]

private theorem cfAdd (p q : ℕ[X]) : coeffs (p+q) = plus (coeffs p) (coeffs q) := by
  funext i
  by_cases hi : i<0 <;> simp [coeffs,plus,hi]

private theorem cfShift (p : ℕ[X]) : coeffs (X*p) = shift (coeffs p) := by
  funext i
  by_cases hi : i≤0
  · by_cases he : i=0
    · subst i; simp [coeffs,shift]
    · simp [coeffs,shift,show i<0 by omega,show i-1<0 by omega]
  · have he : i.toNat = (i-1).toNat+1 := by omega
    simp only [coeffs,shift,if_neg (show ¬i<0 by omega),if_neg (show ¬i-1<0 by omega)]
    rw [he,Polynomial.coeff_X_mul]

abbrev evalAt (z : ℂ) (p : ℕ[X]) : ℂ := p.eval₂ (Nat.castRingHom ℂ) z

private def det (a b : ℂ) : ℝ := a.re*b.im - a.im*b.re
private def cone (z a b : ℂ) := 0 ≤ det a b ∧ 0 ≤ det b (z*a)
private def safe (z : ℂ) (p : ℕ[X]) := evalAt z p = 0 → p = 0
private def safeMix (z : ℂ) (p q : ℕ[X]) := ∀ u v : ℕ, safe z (C u*p+C v*q)

private theorem turn (z a : ℂ) : det a (z*a) = z.im*(a.re^2+a.im^2) := by
  simp only [det,Complex.mul_im,Complex.mul_re]; ring

private theorem turn_nonneg {z : ℂ} (h : 0 < z.im) (a : ℂ) : 0 ≤ det a (z*a) := by
  rw [turn]; exact mul_nonneg h.le (add_nonneg (sq_nonneg _) (sq_nonneg _))

private theorem plusFirst (a b : ℂ) : det (a+b) b = det a b := by
  simp [det]; ring

private theorem linearity (a b c : ℂ) : det a (b+c) = det a b + det a c := by
  simp [det]; ring

private theorem minusLine (a b : ℂ) : det (-a) b = -det a b := by simp [det]; ring

private theorem firstLine (a b c : ℂ) : det (a+b) c = det a c + det b c := by simp [det]; ring

private theorem detSelf (a : ℂ) : det a a = 0 := by simp [det]; ring

private theorem cone_near {z a b : ℂ} (hz : 0<z.im) (h : cone z a b) : cone z (a+b) b := by
  exact ⟨by rw [plusFirst]; exact h.1, by rw [mul_add,linearity]; exact add_nonneg h.2 (turn_nonneg hz b)⟩

private theorem cone_far {z a b : ℂ} (hz : 0<z.im) (h : cone z a b) : cone z a (b+z*a) := by
  exact ⟨by rw [linearity]; exact add_nonneg h.1 (turn_nonneg hz a),
    by rw [firstLine,detSelf,add_zero]; exact h.2⟩

private theorem cone_rotate {z a b : ℂ} (h : cone z a b) : cone z b (z*a) := by
  refine ⟨h.2,?_⟩
  have he : det (z*a) (z*b) = (z.re^2+z.im^2)*det a b := by
    simp only [det,Complex.mul_im,Complex.mul_re]; ring
  rw [he]; exact mul_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) h.1

private theorem cone_scale {z a b : ℂ} (h : cone z a b) (u v : ℕ) : cone z ((u:ℂ)*a) ((v:ℂ)*b) := by
  have h₁ : det ((u:ℂ)*a) ((v:ℂ)*b) = (u:ℝ)*v*det a b := by
    simp [det,Complex.mul_re,Complex.mul_im]; ring
  have h₂ : det ((v:ℂ)*b) (z*((u:ℂ)*a)) = (u:ℝ)*v*det b (z*a) := by
    simp [det,Complex.mul_re,Complex.mul_im]; ring
  have hh : 0 ≤ (u:ℝ)*v := mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  exact ⟨h₁ ▸ mul_nonneg hh h.1,h₂ ▸ mul_nonneg hh h.2⟩

private theorem no_cancel {z a b : ℂ} (hz : 0 < z.im) (h : cone z a b) (he : a+b=0) :
    a=0 ∧ b=0 := by
  have hb : b = -a := eq_neg_of_add_eq_zero_left (add_comm b a ▸ he)
  have h₂ := h.2
  rw [hb,minusLine,turn] at h₂
  have hs : a.re^2+a.im^2 ≤ 0 := by
    by_contra! hp
    linarith [mul_pos hz hp]
  have ha : a=0 := by
    apply Complex.ext <;> simp <;> nlinarith [sq_nonneg a.re,sq_nonneg a.im]
  exact ⟨ha, by simpa [ha] using hb⟩

private theorem scaledZero {u : ℕ} {z : ℂ} {p : ℕ[X]} (h : safe z p)
    (hh : (u:ℂ)*evalAt z p=0) : C u*p=0 := by
  rcases mul_eq_zero.mp hh with hu|hp
  · have : u=0 := Nat.cast_eq_zero.mp hu
    simp [this]
  · simp [h hp]

private theorem safe_mix {z : ℂ} (hz : 0<z.im) {p q : ℕ[X]} (hp : safe z p) (hq : safe z q)
    (h : cone z (evalAt z p) (evalAt z q)) : safeMix z p q := by
  intro u v he
  change (C u*p+C v*q).eval₂ _ _ = 0 at he
  simp only [eval₂_add,eval₂_mul,eval₂_C,Nat.coe_castRingHom] at he
  obtain ⟨ha,hb⟩ := no_cancel hz (cone_scale h u v) he
  rw [scaledZero hp ha,scaledZero hq hb,add_zero]

private theorem safe_shift {z : ℂ} (hz : 0<z.im) {p : ℕ[X]} (hp : safe z p) : safe z (X*p) := by
  have hn : z ≠ 0 := by intro he; simp [he] at hz
  intro he
  obtain hh := mul_eq_zero.mp (show z*evalAt z p=0 by simpa [evalAt,eval₂_mul] using he)
  simp [hp (hh.resolve_left hn)]

private theorem mixed_complex {z : ℂ} (hz : 0<z.im) {a b : Seq} (h : Mixed a b) :
    ∃ p q : ℕ[X], coeffs p = a ∧ coeffs q = b ∧ safe z p ∧ safe z q ∧ cone z (evalAt z p) (evalAt z q) := by
  induction h with
  | base u v =>
    have safec (k : ℕ) : safe z (C k) := by
      intro he; have ht : (k:ℂ)=0 := by simpa [evalAt] using he
      simp [Nat.cast_eq_zero.mp ht]
    refine ⟨C u,C v,cfC u,cfC v,safec u,safec v,?_⟩
    simp [cone,det,evalAt,Complex.mul_im]
    exact mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hz.le (Nat.cast_nonneg _))
  | near _ ih =>
    obtain ⟨p,q,hp,hq,sp,sq,hh⟩ := ih
    refine ⟨p+q,q,by rw [cfAdd,hp,hq],hq,?_,sq,?_⟩
    · simpa using safe_mix hz sp sq hh 1 1
    · simpa [evalAt] using cone_near hz hh
  | far _ ih =>
    obtain ⟨p,q,hp,hq,sp,sq,hh⟩ := ih
    refine ⟨p,q+X*p,hp,by rw [cfAdd,cfShift,hp,hq],sp,?_,?_⟩
    · have hh' : cone z (evalAt z q) (evalAt z (X*p)) := by
        simpa [evalAt,eval₂_mul] using cone_rotate hh
      simpa using safe_mix hz sq (safe_shift hz sp) hh' 1 1
    · simpa [evalAt,eval₂_mul] using cone_far hz hh

private theorem plain_complex {z : ℂ} (hz : 0<z.im) {a b : Seq} (h : Plain a b) :
    ∃ p q : ℕ[X], coeffs p=a ∧ coeffs q=b ∧ safeMix z p q := by
  induction h with
  | near hm =>
    obtain ⟨p,q,hp,hq,sp,sq,hh⟩ := mixed_complex hz hm
    exact ⟨p,q,hp,hq,safe_mix hz sp sq hh⟩
  | far hm =>
    obtain ⟨p,q,hp,hq,sp,sq,hh⟩ := mixed_complex hz hm
    refine ⟨q,X*p,hq,by rw [cfShift,hp],safe_mix hz sq (safe_shift hz sp) ?_⟩
    simpa [evalAt,eval₂_mul] using cone_rotate hh
  | swap _ ih =>
    obtain ⟨p,q,hp,hq,hm⟩ := ih
    exact ⟨q,p,hq,hp,fun u v => by simpa only [add_comm] using hm v u⟩
  | left _ ih =>
    obtain ⟨p,q,hp,hq,hm⟩ := ih
    exact ⟨p+q,q,by rw [cfAdd,hp,hq],hq, fun u v => by
      simpa only [map_add,add_mul,mul_add,add_assoc] using hm u (u+v)⟩
  | right _ ih =>
    obtain ⟨p,q,hp,hq,hm⟩ := ih
    exact ⟨p,p+q,hp,by rw [cfAdd,hp,hq],fun u v => by
      simpa only [map_add,add_mul,mul_add,add_assoc] using hm (u+v) v⟩

private theorem eval_conj (p : ℕ[X]) (z : ℂ) : evalAt (conj z) p = conj (evalAt z p) := by
  induction p using Polynomial.induction_on' with
  | add p q ih₁ ih₂ => simpa only [evalAt, eval₂_add,map_add] using congrArg₂ (·+·) ih₁ ih₂
  | monomial n a => simp [evalAt,eval₂_monomial]

private theorem real_bound (p : ℕ[X]) {x : ℝ} (hx : 0 ≤ x) :
    (p.coeff 0 : ℝ) ≤ (evalAt (x:ℂ) p).re := by
  induction p using Polynomial.induction_on' with
  | add p q ih₁ ih₂ =>
    simpa only [coeff_add,Nat.cast_add,evalAt,eval₂_add,Complex.add_re] using add_le_add ih₁ ih₂
  | monomial n a =>
    cases n with
    | zero => simp [evalAt,eval₂_monomial,coeff_monomial]
    | succ n =>
      simp [evalAt,eval₂_monomial,coeff_monomial,Complex.mul_re,← Complex.ofReal_pow]
      exact mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hx _)

private theorem plain_safe {z : ℂ} (hz : 0<z.im) {a b : Seq} (h : Plain a b) (p : ℕ[X])
    (hp : coeffs p=a) : safe z p := by
  obtain ⟨f,g,hf,_,hg⟩ := plain_complex hz h
  have he := coeffs_inj (hp.trans hf.symm)
  subst f
  simpa using hg 1 0

/-- All complex roots of the disk polynomial are strictly negative real numbers. -/
theorem disk_negative_roots {n start stop target : Nat} (t : Tri 0 n)
    (hs : 0<start) (hj : 0<target) :
    ∃ p : ℕ[X], coeffs p = clusterCoeffs t start stop target ∧
      ∀ z : ℂ, evalAt z p=0 → z.im=0 ∧ z.re<0 := by
  obtain ⟨b,hb⟩ := cluster_plain t start stop target
  obtain ⟨p,_,hp,_,_⟩ := plain_complex (z:=Complex.I) (by simp) hb
  refine ⟨p,hp,?_⟩
  have hc : 0 < p.coeff 0 := by
    have h := cluster_constant_pos (stop:=stop) t hs hj
    rw [← hp] at h
    simpa [coeffs] using h
  have hne : p ≠ 0 := by intro he; simp [he] at hc
  intro z he
  have him : z.im=0 := by
    rcases lt_trichotomy z.im 0 with hn|h₀|hpos
    · have hneg : 0<(conj z).im := by simpa using neg_pos.mpr hn
      exact (hne (plain_safe hneg hb p hp (by rw [eval_conj,he,map_zero]))).elim
    · exact h₀
    · exact (hne (plain_safe hpos hb p hp he)).elim
  refine ⟨him,?_⟩
  by_contra! hr
  have hh := real_bound p hr
  have hz : (z.re:ℂ) = z := by apply Complex.ext <;> simp [him]
  rw [hz, he] at hh
  simp at hh
  omega

/-- The same root statement for any normalized Ptolemy realization. -/
theorem ptolemy_disk_negative_roots {n start stop : Nat} (hs : 0<start)
    (t : Tri 0 n) (Xv : Nat → Nat → Seq) (hD : ∀ i j, nonnegDegrees (Xv i j))
    (h00 : Xv 0 0 = con 0) (ht : Initial Xv t) (hX : Ptolemy n start stop Xv)
    (target : Nat) (hj : 0<target) (hn : target≤n) :
    ∃ p : ℕ[X], coeffs p = Xv 0 target ∧ ∀ z : ℂ, evalAt z p=0 → z.im=0 ∧ z.re<0 := by
  rw [← ptolemy_identification hs t Xv hD h00 ht hX target hn]
  exact disk_negative_roots t hs hj

end DiskLamination
#print axioms DiskLamination.ptolemy_disk_negative_roots


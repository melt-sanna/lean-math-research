import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Finset Real
namespace BernoulliBits
variable {V : Type*} [DecidableEq V]

/-- Independent, possibly inhomogeneous Bernoulli bits, exposed in list order. -/
noncomputable def avg (p : V → ℝ) : List V → (Finset V → ℝ) → ℝ
  | [], f => f ∅
  | x::l, f => (1-p x)*avg p l f + p x*avg p l (fun S => f (insert x S))

variable {p : V → ℝ}

theorem support (l : List V) {f g : Finset V → ℝ}
    (h : ∀ S ⊆ l.toFinset, f S = g S) : avg p l f = avg p l g := by
  induction l generalizing f g with
  | nil => exact h ∅ (by simp)
  | cons x l ih =>
    simp only [avg]
    rw [ih (f := f) (g := g) (fun S hs => h S (by simp; exact hs.trans (subset_insert _ _))),
      ih (f := fun S => f (insert x S)) (g := fun S => g (insert x S)) (fun S hs =>
        h _ (by simpa using insert_subset_insert x hs))]

theorem mono (hp : ∀ v, 0 ≤ p v ∧ p v ≤ 1) (l : List V)
    {f g : Finset V → ℝ} (h : ∀ S ⊆ l.toFinset, f S ≤ g S) : avg p l f ≤ avg p l g := by
  induction l generalizing f g with
  | nil => exact h ∅ (by simp)
  | cons x l ih =>
    apply add_le_add
    · apply mul_le_mul_of_nonneg_left _ (by linarith [(hp x).2])
      exact ih fun S hs => h _ (by simpa using hs.trans (subset_insert x _))
    · apply mul_le_mul_of_nonneg_left _ (hp x).1
      exact ih fun S hs => h _ (by simpa using insert_subset_insert x hs)

theorem const (l : List V) (a : ℝ) : avg p l (fun _ => a) = a := by
  induction l with
  | nil => rfl
  | cons x l ih => simp only [avg,ih]; ring

theorem add (l : List V) (f g : Finset V → ℝ) :
    avg p l (fun S => f S+g S) = avg p l f+avg p l g := by
  induction l generalizing f g with
  | nil => rfl
  | cons x l ih => simp only [avg,ih f g,ih (fun S => f (insert x S)) (fun S => g (insert x S))]; ring

theorem smul (l : List V) (a : ℝ) (f : Finset V → ℝ) :
    avg p l (fun S => a*f S) = a*avg p l f := by
  induction l generalizing f with
  | nil => rfl
  | cons x l ih => simp only [avg,ih f,ih (fun S => f (insert x S))]; ring

theorem sum {I : Type*} (l : List V) (T : Finset I) (f : I → Finset V → ℝ) :
    avg p l (fun S => ∑ i ∈ T, f i S) = ∑ i ∈ T, avg p l (f i) := by
  classical
  induction T using Finset.induction_on with
  | empty => simp [const]
  | insert i T hi ih => simp only [sum_insert hi]; rw [add,ih]

theorem product_bits (l : List V) (hl : l.Nodup) (f₀ f₁ : V → ℝ) :
    avg p l (fun S => ∏ v ∈ l.toFinset, if v ∈ S then f₁ v else f₀ v) =
      ∏ v ∈ l.toFinset, ((1-p v)*f₀ v+p v*f₁ v) := by
  induction l with
  | nil => simp [avg]
  | cons x l ih =>
    obtain ⟨hx,hn⟩ := List.nodup_cons.mp hl
    have hxl : x ∉ l.toFinset := by simpa using hx
    simp only [List.toFinset_cons,prod_insert hxl,avg]
    have h0 := support (p := p) l (f := fun S =>
      (if x ∈ S then f₁ x else f₀ x) * ∏ v ∈ l.toFinset, if v ∈ S then f₁ v else f₀ v)
      (g := fun S => f₀ x * ∏ v ∈ l.toFinset, if v ∈ S then f₁ v else f₀ v)
      (fun S hS => by rw [if_neg (fun h => hxl (hS h))])
    have h1 : ∀ S : Finset V, (∏ v ∈ l.toFinset, if v ∈ insert x S then f₁ v else f₀ v) =
        ∏ v ∈ l.toFinset, if v ∈ S then f₁ v else f₀ v := by
      intro S
      apply prod_congr rfl
      intro v hv
      have ne : v ≠ x := by rintro rfl; exact hxl hv
      simp [ne]
    simp only [mem_insert_self,if_true,h1,h0,smul,ih hn]
    ring

/-- Exponential concentration for a real observable with known single-bit
oscillations. The quadratic cost charges each bit its Bernoulli variance. -/
theorem mgf (hp : ∀ v, 0 ≤ p v ∧ p v ≤ 1)
    (l : List V) (hl : l.Nodup) (f : Finset V → ℝ) (c : V → ℝ)
    (hc : ∀ v ∈ l, 0 ≤ c v) (lip : ∀ v ∈ l, ∀ S ⊆ l.toFinset, |f (insert v S)-f S| ≤ c v)
    (t : ℝ) (ht : 0 ≤ t) (scale : ∀ v ∈ l, t*c v ≤ 1) :
    avg p l (fun S => exp (t*f S)) ≤
      exp (t*avg p l f + ∑ v ∈ l.toFinset, p v*(1-p v)*(t*c v)^2) := by
  induction l generalizing f with
  | nil => simp [avg]
  | cons x l ih =>
    obtain ⟨hx,hn⟩ := List.nodup_cons.mp hl
    have hxl : x ∉ l.toFinset := by simpa using hx
    let fx := fun S => f (insert x S)
    let a := avg p l f
    let b := avg p l fx
    let z := (1-p x)*a + p x*b
    let v₀ := ∑ v ∈ l.toFinset, p v*(1-p v)*(t*c v)^2
    have sub : l.toFinset ⊆ (x::l).toFinset := by simp
    have sub' (S : Finset V) (hS : S ⊆ l.toFinset) : insert x S ⊆ (x::l).toFinset := by
      simpa using insert_subset_insert x hS
    have hc' := fun v (hv : v ∈ l) => hc v (List.mem_cons_of_mem x hv)
    have sc' := fun v (hv : v ∈ l) => scale v (List.mem_cons_of_mem x hv)
    have l₀ := fun v (hv : v ∈ l) S (hS : S ⊆ l.toFinset) =>
      lip v (List.mem_cons_of_mem x hv) S (hS.trans sub)
    have l₁ : ∀ v ∈ l, ∀ S ⊆ l.toFinset, |fx (insert v S)-fx S| ≤ c v := by
      intro v hv S hS
      simpa [fx,insert_comm] using lip v (List.mem_cons_of_mem x hv) _ (sub' S hS)
    have IH₀ := ih hn f hc' l₀ sc'
    have IH₁ := ih hn fx hc' l₁ sc'
    have one := fun S (hS : S ⊆ l.toFinset) =>
      abs_le.mp (lip x (List.mem_cons_self ..) S (hS.trans sub))
    have ba : |b-a| ≤ c x := by
      have lo := mono (p := p) hp l (f := fun S => f S + -c x) (g := fx)
        (fun S hS => by dsimp [fx]; linarith [(one S hS).1])
      have hi := mono (p := p) hp l (f := fx) (g := fun S => f S+c x)
        (fun S hS => by dsimp [fx]; linarith [(one S hS).2])
      rw [add,const] at lo hi
      dsimp [a,b]
      exact abs_le.mpr ⟨by linarith,by linarith⟩
    have q0 := (hp x).1
    have q1 := (hp x).2
    let u := t*(b-a)
    have hu : |u| ≤ t*c x := by dsimp [u]; rw [abs_mul,abs_of_nonneg ht]; gcongr
    have htc := scale x (List.mem_cons_self ..)
    have small {y : ℝ} (hy : |y| ≤ 1) : exp y ≤ 1+y+y^2 := by
      have H := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le hy)).2
      nlinarith [sq_abs y]
    have aa : |(-p x)*u| ≤ 1 := by
      rw [abs_mul,abs_neg,abs_of_nonneg q0]
      exact (mul_le_mul_of_nonneg_right q1 (abs_nonneg _)).trans (by simpa using hu.trans htc)
    have bb : |(1-p x)*u| ≤ 1 := by
      rw [abs_mul,abs_of_nonneg (by linarith : 0 ≤ 1-p x)]
      calc
        _ ≤ 1*|u| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
        _ ≤ _ := by simpa using hu.trans htc
    have hsq : u^2 ≤ (t*c x)^2 := by nlinarith [sq_abs u, pow_le_pow_left₀ (abs_nonneg u) hu 2]
    have mix : (1-p x)*exp ((-p x)*u)+p x*exp ((1-p x)*u) ≤
        exp (p x*(1-p x)*(t*c x)^2) := by
      have M := add_le_add (mul_le_mul_of_nonneg_left (small aa) (by linarith : 0 ≤ 1-p x))
        (mul_le_mul_of_nonneg_left (small bb) q0)
      have B := mul_le_mul_of_nonneg_left hsq (mul_nonneg q0 (by linarith : 0 ≤ 1-p x))
      have H := Real.add_one_le_exp (p x*(1-p x)*(t*c x)^2)
      nlinarith
    change (1-p x)*avg p l (fun S => exp (t*f S))+p x*avg p l (fun S => exp (t*fx S)) ≤ _
    calc
      _ ≤ (1-p x)*exp (t*a+v₀)+p x*exp (t*b+v₀) :=
        add_le_add (mul_le_mul_of_nonneg_left IH₀ (by linarith)) (mul_le_mul_of_nonneg_left IH₁ q0)
      _ = exp (t*z+v₀)*((1-p x)*exp ((-p x)*u)+p x*exp ((1-p x)*u)) := by
        rw [show t*a+v₀ = (t*z+v₀)+(-p x)*u by dsimp [z,u]; ring,
            show t*b+v₀ = (t*z+v₀)+(1-p x)*u by dsimp [z,u]; ring,
            exp_add (t*z+v₀) ((-p x)*u),exp_add (t*z+v₀) ((1-p x)*u)]
        ring
      _ ≤ exp (t*z+v₀)*exp (p x*(1-p x)*(t*c x)^2) := mul_le_mul_of_nonneg_left mix (exp_pos _).le
      _ = _ := by rw [←exp_add,List.toFinset_cons,sum_insert hxl]; dsimp [z,a,b,fx,v₀,avg]; ring

#print axioms mgf

theorem upper_tail (hp : ∀ v, 0 ≤ p v ∧ p v ≤ 1)
    (l : List V) (hl : l.Nodup) (f : Finset V → ℝ) (c : V → ℝ)
    (hc : ∀ v ∈ l, 0 ≤ c v) (lip : ∀ v ∈ l, ∀ S ⊆ l.toFinset, |f (insert v S)-f S| ≤ c v)
    (t a : ℝ) (ht : 0 ≤ t) (scale : ∀ v ∈ l, t*c v ≤ 1) :
    avg p l (fun S => if a ≤ f S then (1:ℝ) else 0) ≤
      exp (t*(avg p l f-a) + ∑ v ∈ l.toFinset, p v*(1-p v)*(t*c v)^2) := by
  have H := mono (p := p) hp l (f := fun S => if a ≤ f S then (1:ℝ) else 0)
    (g := fun S => exp (-(t*a)) * exp (t*f S)) (fun S _ => by
      rw [←exp_add]
      split_ifs with h
      · exact Real.one_le_exp (by nlinarith [mul_le_mul_of_nonneg_left h ht])
      · exact (exp_pos _).le)
  rw [smul] at H
  apply H.trans
  calc
    _ ≤ _ := mul_le_mul_of_nonneg_left (mgf hp l hl f c hc lip t ht scale) (exp_pos _).le
    _ = _ := by rw [←exp_add]; congr 1; ring

def test (Y N S : Finset V) : ℝ := if Y ⊆ S ∧ Disjoint N S then 1 else 0

theorem test_mul (Y N Z M S : Finset V) :
    test Y N S * test Z M S = test (Y∪Z) (N∪M) S := by
  simp only [test,union_subset_iff,disjoint_union_left]
  split_ifs <;> simp_all

theorem cylinder (l : List V) (hl : l.Nodup) (Y N : Finset V)
    (hY : Y ⊆ l.toFinset) (hN : N ⊆ l.toFinset) (dis : Disjoint Y N) :
    avg p l (test Y N) = (∏ v ∈ Y, p v) * ∏ v ∈ N, (1-p v) := by
  classical
  let f₀ (v : V) : ℝ := if v ∈ Y then 0 else 1
  let f₁ (v : V) : ℝ := if v ∈ N then 0 else 1
  have eqn (S : Finset V) : test Y N S =
      ∏ v ∈ l.toFinset, if v ∈ S then f₁ v else f₀ v := by
    by_cases hy : Y ⊆ S
    · by_cases hn : Disjoint N S
      · rw [test,if_pos ⟨hy,hn⟩]
        symm
        apply prod_eq_one
        intro v _
        by_cases hv : v ∈ S
        · have h : v ∉ N := fun h => Finset.disjoint_left.mp hn h hv
          simp [hv,f₁,h]
        · have h : v ∉ Y := fun h => hv (hy h)
          simp [hv,f₀,h]
      · obtain ⟨v,hvn,hvs⟩ := Finset.not_disjoint_iff.mp hn
        simp only [test,hn,and_false,if_false]
        exact (prod_eq_zero (hN hvn) (by simp [hvs,f₁,hvn])).symm
    · obtain ⟨v,hvy,hvs⟩ := Set.not_subset.mp hy
      change v ∉ S at hvs
      change v ∈ Y at hvy
      simp only [test,hy,false_and,if_false]
      exact (prod_eq_zero (hY hvy) (by simp [hvs,f₀,hvy])).symm
  rw [support (p := p) l (fun S _ => eqn S),product_bits l hl]
  have factors (v : V) :
      (1-p v)*f₀ v+p v*f₁ v = (if v ∈ Y then p v else 1)*(if v ∈ N then 1-p v else 1) := by
    by_cases hy : v ∈ Y
    · have hn := Finset.disjoint_left.mp dis hy
      simp [hy,hn,f₀,f₁]
    · by_cases hn : v ∈ N <;> simp [hy,hn,f₀,f₁]
  simp_rw [factors,prod_mul_distrib,←prod_filter]
  rw [show l.toFinset.filter (fun v => v ∈ Y) = Y by
        ext v; simp only [mem_filter]; exact ⟨And.right,fun h => ⟨hY h,h⟩⟩,
      show l.toFinset.filter (fun v => v ∈ N) = N by
        ext v; simp only [mem_filter]; exact ⟨And.right,fun h => ⟨hN h,h⟩⟩]

#print axioms upper_tail
#print axioms cylinder

theorem agree_on (p q : V → ℝ) (M : Finset V) (same : ∀ v ∈ M, p v = q v)
    (l : List V) (f : Finset V → ℝ) (outside : ∀ v ∉ M, ∀ S, f (insert v S) = f S) :
    avg p l f = avg q l f := by
  induction l generalizing f with
  | nil => rfl
  | cons v l ih =>
    have H := ih f outside
    have H' := ih (fun S => f (insert v S)) (by
      intro u hu S; rw [insert_comm v u]; exact outside u hu _)
    by_cases hv : v ∈ M
    · simp only [avg,H,H',same v hv]
    · simp only [avg,H,outside v hv]; ring

theorem exists_le_of_avg_lt (p : V → ℝ) (hp : ∀ v, 0 ≤ p v ∧ p v ≤ 1)
    (l : List V) (f : Finset V → ℝ) (a : ℝ) (h : avg p l f < a) :
    ∃ S ⊆ l.toFinset, f S < a := by
  by_contra! hn
  have H := mono (p := p) hp l (f := fun _ => a) (g := f) hn
  rw [const] at H
  linarith
end BernoulliBits

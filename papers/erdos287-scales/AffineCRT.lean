import PrimeWindow
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Nat.GCD.BigOperators

open Finset
namespace EgyptianWindow.AffineCRT

/-- The pre-sieve contains all primes up to the largest slope. -/
def Covered (F : Finset ℕ) (W : ℕ) : Prop :=
  ∀ a ∈ F, ∀ p : ℕ, p.Prime → p ≤ a → p ∣ W

def Modulus (F : Finset ℕ) (W : ℕ) (D : ℕ → ℕ) := W * ∏ a ∈ F, D a

def Row (F : Finset ℕ) (W : ℕ) (D : ℕ → ℕ) (t : ℕ) : Prop :=
  W ∣ t ∧ ∀ a ∈ F, D a ∣ a*t+1

def DisjointModuli (F : Finset ℕ) (D : ℕ → ℕ) : Prop :=
  ∀ a ∈ F, ∀ b ∈ F, a ≠ b → (D a).Coprime (D b)

private theorem collision {p a b t : ℕ} (lt : a<b)
    (h₁ : p ∣ a*t+1) (h₂ : p ∣ b*t+1) : p ∣ b-a := by
  have c : a*(b*t+1) ≡ b*(a*t+1) [MOD p] :=
    (h₂.mul_left a).modEq_zero_nat.trans (h₁.mul_left b).zero_modEq_nat
  rw [show a*(b*t+1) = a*b*t+a by ring,show b*(a*t+1) = a*b*t+b by ring] at c
  exact (Nat.modEq_iff_dvd' lt.le).mp (c.add_left_cancel' _)

private theorem small_factor_absurd {p u W : ℕ} (hp : p.Prime)
    (du : p ∣ u) (dw : p ∣ W) (hu : u.Coprime W) : False :=
  hp.ne_one (Nat.eq_one_of_dvd_coprimes hu du dw)

theorem disjoint_of_row {F : Finset ℕ} {W : ℕ} {D : ℕ → ℕ} {t : ℕ}
    (cw : Covered F W) (hw : ∀ a ∈ F, (D a).Coprime W)
    (ht : Row F W D t) : DisjointModuli F D := by
  intro a ha b hb neq
  apply Nat.coprime_of_dvd
  intro p hp hpa hpb
  have fa := hpa.trans (ht.2 a ha)
  have fb := hpb.trans (ht.2 b hb)
  rcases lt_or_gt_of_ne neq with h | h
  · have bound := Nat.le_of_dvd (Nat.sub_pos_of_lt h) (collision h fa fb)
    exact small_factor_absurd hp hpa (cw b hb p hp (by omega)) (hw a ha)
  · have bound := Nat.le_of_dvd (Nat.sub_pos_of_lt h) (collision h fb fa)
    exact small_factor_absurd hp hpb (cw a ha p hp (by omega)) (hw b hb)

private theorem single_class (a d : ℕ) (hd : d ≠ 0) (cop : a.Coprime d) :
    ∃ r : ℕ, ∀ t, d ∣ a*t+1 ↔ t ≡ r [MOD d] := by
  have : NeZero d := ⟨hd⟩
  let u := ZMod.unitOfCoprime a cop
  let z : ZMod d := -((u⁻¹ : (ZMod d)ˣ) : ZMod d)
  refine ⟨z.val,fun t => ?_⟩
  rw [←ZMod.natCast_eq_zero_iff,←ZMod.natCast_eq_natCast_iff,ZMod.natCast_zmod_val,
    Nat.cast_add,Nat.cast_mul,Nat.cast_one]
  have hu : (u : ZMod d) = a := rfl
  rw [←hu]
  change (u : ZMod d)*(t : ZMod d)+1=0 ↔ (t : ZMod d)=z
  have hz : (u : ZMod d)*z = -1 := by simp [z]
  constructor
  · intro h
    apply u.isUnit.mul_right_inj.mp
    rw [hz]
    exact eq_neg_of_add_eq_zero_left h
  · rintro h; rw [h,hz]; simp

/-- For arbitrary finite collections of admissible divisor vectors the affine
congruences cut out exactly one full residue class. -/
theorem class_of_disjoint (F : Finset ℕ) (W : ℕ) (D : ℕ → ℕ)
    (pos : ∀ a ∈ F, 0 < D a) (unit : ∀ a ∈ F, a.Coprime (D a))
    (cop : ∀ a ∈ F, (D a).Coprime W) (pairs : DisjointModuli F D) :
    ∃ r : ℕ, ∀ t, Row F W D t ↔ t ≡ r [MOD Modulus F W D] := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    exact ⟨0,fun t => by simp [Row,Modulus,Nat.modEq_zero_iff_dvd]⟩
  | @insert a P fresh ih =>
    have old {b : ℕ} (hb : b ∈ P) : b ∈ insert a P := mem_insert_of_mem hb
    have here : a ∈ insert a P := mem_insert_self ..
    obtain ⟨s,hs⟩ := ih (fun b hb => pos b (old hb)) (fun b hb => unit b (old hb))
      (fun b hb => cop b (old hb)) (fun b hb c hc => pairs b (old hb) c (old hc))
    obtain ⟨u,hu⟩ := single_class a (D a) (pos a here).ne' (unit a here)
    have hcop : (D a).Coprime (Modulus P W D) :=
      (cop a here).mul_right (Nat.coprime_prod_right_iff.mpr (fun b hb =>
        pairs a here b (old hb) (by rintro rfl; exact fresh hb)))
    let r := Nat.chineseRemainder hcop u s
    refine ⟨r.val,fun t => ?_⟩
    have prod : Modulus (insert a P) W D = D a * Modulus P W D := by
      simp only [Modulus,prod_insert fresh]; ring
    rw [prod,←Nat.modEq_and_modEq_iff_modEq_mul hcop]
    have cond : Row (insert a P) W D t ↔ D a ∣ a*t+1 ∧ Row P W D t := by
      simp [Row]; tauto
    rw [cond,hu,hs]
    exact and_congr ⟨fun h => h.trans r.prop.1.symm,fun h => h.trans r.prop.1⟩
      ⟨fun h => h.trans r.prop.2.symm,fun h => h.trans r.prop.2⟩

/-- The pre-sieve makes every relevant slope invertible modulo its divisor. -/
theorem slope_unit {F : Finset ℕ} {W a u : ℕ} (cw : Covered F W) (ha : a ∈ F)
    (apos : 0 < a) (cop : u.Coprime W) : a.Coprime u := by
  apply Nat.coprime_of_dvd
  intro p hp hpa hpu
  exact small_factor_absurd hp hpu (cw a ha p hp (Nat.le_of_dvd apos hpa)) cop

/-- All prime factors of the slope already occur in the counting modulus,
so the scaling of the interval cancels the scaling of the totient. -/
theorem totient_scale (a q : ℕ) (ha : a ≠ 0) (hq : q ≠ 0)
    (inc : a.primeFactors ⊆ q.primeFactors) : (a*q).totient = a*q.totient := by
  have primes : (a*q).primeFactors=q.primeFactors := by
    rw [Nat.primeFactors_mul ha hq,union_eq_right.mpr inc]
  have e := Nat.totient_mul_prod_primeFactors (a*q)
  rw [primes,mul_assoc,←Nat.totient_mul_prod_primeFactors q,←mul_assoc] at e
  exact Nat.eq_of_mul_eq_mul_right (prod_pos fun n hn =>
    Nat.pos_of_mem_primeFactors hn) e

#print axioms class_of_disjoint
#print axioms totient_scale

theorem reduced {F : Finset ℕ} {W : ℕ} {D : ℕ → ℕ} {t m : ℕ}
    (cw : Covered F W) (hw : ∀ a ∈ F, (D a).Coprime W)
    (ht : Row F W D t) (hm : m ∈ F) (dm : D m=1) :
    (m*t+1).Coprime (m * Modulus F W D) := by
  have avoid (p : ℕ) (hp : p.Prime) (dv : p ∣ m*t+1) : ¬p ∣ m*t := by
    intro d
    exact hp.not_dvd_one ((Nat.dvd_add_iff_right d).mpr dv)
  apply Nat.Coprime.mul_right
  · apply Nat.coprime_of_dvd
    exact fun p hp dv d => avoid p hp dv (d.mul_right t)
  · apply Nat.Coprime.mul_right
    · apply Nat.coprime_of_dvd
      exact fun p hp dv d => avoid p hp dv ((d.trans ht.1).mul_left m)
    · apply Nat.coprime_prod_right_iff.mpr
      intro a ha
      apply Nat.coprime_of_dvd
      intro p hp dv du
      rcases lt_trichotomy a m with h | h | h
      · have d := collision h (du.trans (ht.2 a ha)) dv
        exact small_factor_absurd hp du (cw m hm p hp ((Nat.le_of_dvd (by omega) d).trans (Nat.sub_le ..))) (hw a ha)
      · subst a; exact hp.not_dvd_one (dm ▸ du)
      · have d := collision h dv (du.trans (ht.2 a ha))
        exact small_factor_absurd hp du (cw a ha p hp ((Nat.le_of_dvd (by omega) d).trans (Nat.sub_le ..))) (hw a ha)

#print axioms reduced
end EgyptianWindow.AffineCRT

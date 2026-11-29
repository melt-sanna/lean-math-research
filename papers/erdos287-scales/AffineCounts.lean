import Mathlib.Data.Nat.ModEq
import PrimeWindow
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr

open Finset
namespace EgyptianWindow.AffineCounts

/-- Prime values of an affine form along one residue class, transferred to
a single progression of primes. The endpoints on both sides are exact. -/
theorem image_affine_primes (a b X Y q r : ℕ) (ha : 0 < a) :
    (((Ioc X Y).filter fun n => n ≡ r [MOD q] ∧ (a*n+b).Prime).image
      (fun n => a*n+b)) =
    (Ioc (a*X+b) (a*Y+b)).filter fun p => p ≡ a*r+b [MOD a*q] ∧ p.Prime := by
  ext p
  simp only [mem_image,mem_filter,mem_Ioc]
  constructor
  · rintro ⟨n,⟨⟨lo,up⟩,hr,hp⟩,rfl⟩
    exact ⟨⟨by gcongr,by gcongr⟩,(hr.mul_left' a).add_right b,hp⟩
  · rintro ⟨⟨lo,up⟩,hr,hp⟩
    have bsmall : b ≤ p := by omega
    have hm : p ≡ b [MOD a] :=
      (hr.of_dvd (dvd_mul_right a q)).trans Nat.ModEq.modulus_mul_add
    obtain ⟨n,hn⟩ := (Nat.modEq_iff_dvd' bsmall).mp hm.symm
    have eqn : a*n+b=p := by omega
    rw [←eqn] at lo up hr hp
    have nlo : X<n := by exact (Nat.mul_lt_mul_left ha).mp (by omega)
    have nup : n≤Y := by exact Nat.le_of_mul_le_mul_left (by omega : a*n≤a*Y) ha
    exact ⟨n,⟨⟨nlo,nup⟩,Nat.ModEq.mul_left_cancel' ha.ne' (hr.add_right_cancel' b),hp⟩,eqn⟩

def primeProgression (x q r : ℕ) : Finset ℕ :=
  (range (x+1)).filter fun p => p ≡ r [MOD q] ∧ p.Prime

theorem partition (x y q r : ℕ) (hxy : x ≤ y) :
    (primeProgression x q r).card + ((Ioc x y).filter fun p => p ≡ r [MOD q] ∧ p.Prime).card =
      (primeProgression y q r).card := by
  classical
  let hi := (Ioc x y).filter fun p => p ≡ r [MOD q] ∧ p.Prime
  have dis : Disjoint (primeProgression x q r) hi := by
    refine disjoint_left.mpr (fun n hx hn => ?_)
    have l := mem_range.mp (mem_filter.mp hx).1
    have u := (mem_Ioc.mp (mem_filter.mp hn).1).1
    omega
  have eqn : primeProgression x q r ∪ hi = primeProgression y q r := by
    ext n
    simp only [primeProgression,hi,mem_union,mem_filter,mem_range,mem_Ioc]
    grind
  simpa [hi,card_union_of_disjoint dis] using congrArg card eqn

/-- Endpoint errors for the classical prime counting functions control
mean errors for affine prime values, with no loss from repeated moduli. -/
theorem mean_error (a b X Y R : ℕ) (ha : 0 < a) (hXY : X ≤ Y)
    (r : ℕ → ℕ) (center : ℕ → ℕ → ℝ) (err : ℕ → ℕ → ℝ)
    (positive : ∀ x q, 0 ≤ err x q)
    (bounds : ∀ q ∈ Icc 1 R, ∀ z ∈ ({X,Y} : Finset ℕ),
      |((primeProgression (a*z+b) (a*q) (a*r q+b)).card : ℝ) - center (a*z+b) (a*q)| ≤ err (a*z+b) (a*q)) :
    (∑ q ∈ Icc 1 R,
      |(((Ioc X Y).filter fun n => n ≡ r q [MOD q] ∧ (a*n+b).Prime).card : ℝ) -
        (center (a*Y+b) (a*q) - center (a*X+b) (a*q))|) ≤
      ∑ d ∈ Icc 1 (a*R), (err (a*Y+b) d + err (a*X+b) d) := by
  classical
  let E (d : ℕ) := err (a*Y+b) d + err (a*X+b) d
  have inj : Function.Injective (fun n : ℕ => a*n+b) := by
    intro n m h
    exact Nat.eq_of_mul_eq_mul_left ha (Nat.add_right_cancel h)
  calc
    _ ≤ ∑ q ∈ Icc 1 R, E (a*q) := by
      apply sum_le_sum
      intro q hq
      have same := congrArg card (image_affine_primes a b X Y q (r q) ha)
      rw [card_image_of_injective _ inj] at same
      have part := partition (a*X+b) (a*Y+b) (a*q) (a*r q+b) (by gcongr)
      rw [←same] at part
      have realPart := congrArg (fun t : ℕ => (t : ℝ)) part
      push_cast at realPart
      have hx := bounds q hq X (by simp)
      have hy := bounds q hq Y (by simp)
      dsimp only [E]
      rw [abs_le] at hx hy ⊢
      constructor <;> linarith
    _ = ∑ d ∈ (Icc 1 R).image (a*·), E d := by
      rw [sum_image]
      intro x _ y _ eqn
      exact Nat.eq_of_mul_eq_mul_left ha eqn
    _ ≤ _ := by
      apply sum_le_sum_of_subset_of_nonneg
      · intro d hd
        obtain ⟨q,hq,rfl⟩ := mem_image.mp hd
        obtain ⟨lo,up⟩ := mem_Icc.mp hq
        exact mem_Icc.mpr ⟨Nat.mul_pos ha lo,Nat.mul_le_mul_left a up⟩
      · intro i _ _
        exact add_nonneg (positive _ _) (positive _ _)

#print axioms mean_error
end EgyptianWindow.AffineCounts

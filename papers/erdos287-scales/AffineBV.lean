import AffineCriterion
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Data.Set.Card
import Mathlib.Algebra.Order.Archimedean.Real.Basic
open Finset Classical
namespace EgyptianWindow.AffineCRT
open EgyptianWindow.AffineCounts

theorem piCount_eq (x : ℕ) : piCount x = x.primeCounting := by
  simp [piCount,primeProgression,Nat.primeCounting,Nat.primeCounting',Nat.count_eq_card_filter_range,
    Nat.modEq_one]

/-- The definition with a real endpoint and a modular residue matches the
inclusive counting convention of the public Bombieri--Vinogradov theorem. -/
noncomputable def countZ (x : ℝ) (q : ℕ) (r : ZMod q) :=
  {p : ℕ | p.Prime ∧ (p : ZMod q)=r ∧ (p:ℝ)≤x}.ncard

theorem countZ_nat (x q r : ℕ) :
    countZ x q (r : ZMod q) = (primeProgression x q r).card := by
  have eqn : {p : ℕ | p.Prime ∧ (p : ZMod q)=r ∧ (p:ℝ)≤x} =
      (primeProgression x q r : Set ℕ) := by
    ext p
    change (p.Prime ∧ (p : ZMod q)=r ∧ (p:ℝ)≤x) ↔ p ∈ primeProgression x q r
    simp only [primeProgression,mem_filter,mem_range,ZMod.natCast_eq_natCast_iff,Nat.cast_le,
      Nat.lt_succ_iff]
    tauto
  rw [countZ,eqn,Set.ncard_coe_finset]

noncomputable def bvError (x : ℝ) (q : ℕ) : ℝ :=
  ⨆ u : (ZMod q)ˣ, |(countZ x q u : ℝ)-(⌊x⌋₊.primeCounting : ℝ)/q.totient|

theorem maxError_eq_bvError (x q : ℕ) (hq : 0<q) : maxError x q = bvError x q := by
  have : NeZero q := ⟨hq.ne'⟩
  have ub (u : (ZMod q)ˣ) :
      |(countZ x q u : ℝ) - (x.primeCounting : ℝ)/q.totient| ≤ bvError x q := by
    unfold bvError
    rw [Nat.floor_natCast]
    exact le_ciSup (f := fun v : (ZMod q)ˣ =>
      |(countZ x q v : ℝ) - (x.primeCounting : ℝ)/q.totient|)
      (Set.Finite.bddAbove (Set.finite_range _)) u
  apply le_antisymm
  · apply max'_le
    intro e he
    rcases mem_insert.mp he with rfl | he
    · exact (abs_nonneg _).trans (ub 1)
    · obtain ⟨r,hr,rfl⟩ := mem_image.mp he
      have cop := (mem_filter.mp hr).2
      simpa only [ZMod.coe_unitOfCoprime,countZ_nat,piCount_eq] using ub (ZMod.unitOfCoprime r cop)
  · apply ciSup_le
    intro u
    have h := error_bound x q (u : ZMod q).val hq (ZMod.val_coe_unit_coprime u)
    simpa only [←countZ_nat,ZMod.natCast_zmod_val,Nat.floor_natCast,piCount_eq] using h

/-- A fixed dilation of the modulus samples an injective subset of the BV
sum. The bound is valid for either endpoint of an affine counting window. -/
theorem sum_scaled_le (m x R T : ℕ) (mp : 0<m) (cut : m*R ≤ T) :
    ∑ q ∈ Icc 1 R, maxError x (m*q) ≤ ∑ q ∈ Icc 1 T, bvError x q := by
  classical
  calc
    _ = ∑ q ∈ (Icc 1 R).image (m*·), bvError x q := by
      rw [sum_image]
      · exact sum_congr rfl fun q hq => maxError_eq_bvError _ _ (Nat.mul_pos mp (mem_Icc.mp hq).1)
      · exact fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left mp h
    _ ≤ _ := by
      apply sum_le_sum_of_subset_of_nonneg
      · intro q hq
        obtain ⟨i,hi,rfl⟩ := mem_image.mp hq
        obtain ⟨lo,up⟩ := mem_Icc.mp hi
        exact mem_Icc.mpr ⟨Nat.mul_pos mp lo,(Nat.mul_le_mul_left _ up).trans cut⟩
      · intro i hi _
        rw [←maxError_eq_bvError _ _ (mem_Icc.mp hi).1]
        exact le_max' _ _ (mem_insert_self ..)

#print axioms sum_scaled_le
end EgyptianWindow.AffineCRT

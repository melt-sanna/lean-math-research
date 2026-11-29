import AffineCRT
import AffineCounts
import Mathlib.Data.Int.CardIntervalMod

open Finset
namespace EgyptianWindow.AffineCRT
open Classical

def blocks (D E : ℕ → ℕ) (a : ℕ) := Nat.lcm (D a) (E a)

theorem two_rows {F : Finset ℕ} {W t : ℕ} {D E : ℕ → ℕ} :
    Row F W (blocks D E) t ↔ Row F W D t ∧ Row F W E t := by
  simp only [Row,blocks,Nat.lcm_dvd_iff]
  grind

/-- Compare the count in one residue class to the interval length divided by
the modulus. This holds even if the modulus exceeds the interval length. -/
theorem class_size (X Y q r : ℕ) (xy : X ≤ Y) (hq : 0<q) :
    |(((Ioc X Y).filter fun n => n ≡ r [MOD q]).card : ℝ) -
      ((Y : ℝ)-X)/q| ≤ 1 := by
  let A : ℚ := (X-r : ℚ)/q
  let B : ℚ := (Y-r : ℚ)/q
  have ab : A ≤ B := by dsimp [A,B]; gcongr
  have floor := Nat.Ioc_filter_modEq_card X Y hq r
  change (_ : ℤ) = max (⌊B⌋-⌊A⌋) 0 at floor
  rw [max_eq_left (sub_nonneg.mpr (Int.floor_mono ab))] at floor
  have f : ((((Ioc X Y).filter fun n => n ≡ r [MOD q]).card : ℕ) : ℚ) =
      (⌊B⌋ : ℚ)-(⌊A⌋ : ℚ) := by exact_mod_cast floor
  have x := Int.floor_le A
  have y := Int.floor_le B
  have x' := Int.lt_floor_add_one A
  have y' := Int.lt_floor_add_one B
  have step : ((Y : ℚ)-X)/q=B-A := by dsimp [A,B]; ring
  have rat : |((((Ioc X Y).filter fun n => n ≡ r [MOD q]).card : ℕ) : ℚ) -
      ((Y : ℚ)-X)/q| ≤ 1 := by rw [step,f,abs_le]; constructor <;> linarith
  have lift : ((|((((Ioc X Y).filter fun n => n ≡ r [MOD q]).card : ℕ) : ℚ) -
      ((Y : ℚ)-X)/q| : ℚ) : ℝ) ≤ ((1 : ℚ) : ℝ) := Rat.cast_le.mpr rat
  simpa only [Rat.cast_abs,Rat.cast_sub,Rat.cast_natCast,Rat.cast_div,Rat.cast_one] using lift

noncomputable def countRow (T F : Finset ℕ) (W : ℕ) (D : ℕ → ℕ) : ℝ :=
  ((T.filter (Row F W D)).card : ℝ)

noncomputable def firstMain (F : Finset ℕ) (W X Y : ℕ) (D : ℕ → ℕ) : ℝ :=
  if DisjointModuli F D then ((Y:ℝ)-X)/(Modulus F W D) else 0

theorem row_error {F : Finset ℕ} {W X Y : ℕ} {D : ℕ → ℕ} (xy : X≤Y) (wp : 0<W)
    (cw : Covered F W) (ap : ∀ a ∈ F, 0<a)
    (dp : ∀ a ∈ F, 0<D a) (cop : ∀ a ∈ F, (D a).Coprime W) :
    |countRow (Ioc X Y) F W D - firstMain F W X Y D| ≤ 1 := by
  by_cases pairs : DisjointModuli F D
  · obtain ⟨r,hr⟩ := class_of_disjoint F W D dp
      (fun a ha => slope_unit cw ha (ap a ha) (cop a ha)) cop pairs
    have eqn : (Ioc X Y).filter (Row F W D) =
        (Ioc X Y).filter (fun n => n ≡ r [MOD Modulus F W D]) := by ext; simp [hr]
    simpa [countRow,firstMain,pairs,eqn] using
      class_size X Y (Modulus F W D) r xy (Nat.mul_pos wp (prod_pos dp))
  · have none : (Ioc X Y).filter (Row F W D) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro t ht
      exact pairs (disjoint_of_row cw cop (mem_filter.mp ht).2)
    simp [countRow,firstMain,pairs,none]

/-- Arbitrary signed sieve coefficients, with the pre-sieve restriction
incorporated in each row. -/
noncomputable def moment {ι : Type*} (T F : Finset ℕ) (W : ℕ)
    (L : Finset ι) (d : ι → ℕ → ℕ) (w : ι → ℝ) : ℝ :=
  ∑ n ∈ T, (∑ i ∈ L, if Row F W (d i) n then w i else 0)^2

noncomputable def quadratic {ι : Type*} (L : Finset ι) (d : ι → ℕ → ℕ) (w : ι → ℝ)
    (kernel : (ℕ → ℕ) → ℝ) : ℝ :=
  ∑ i ∈ L, ∑ j ∈ L, w i*w j*kernel (blocks (d i) (d j))

theorem expand {ι : Type*} (T F : Finset ℕ) (W : ℕ) (L : Finset ι)
    (d : ι → ℕ → ℕ) (w : ι → ℝ) :
    moment T F W L d w = quadratic L d w (countRow T F W) := by
  classical
  unfold moment quadratic
  simp_rw [sq,sum_mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [countRow,show ((T.filter (Row F W (blocks (d i) (d j)))).card : ℝ) =
      ∑ n ∈ T, (if Row F W (blocks (d i) (d j)) n then (1:ℝ) else 0) by simp,
    mul_sum]
  apply sum_congr rfl
  intro n _
  rw [two_rows]
  split_ifs <;> simp_all

theorem compare {ι : Type*} (L : Finset ι) (d : ι → ℕ → ℕ) (w : ι → ℝ)
    (g h e : (ℕ → ℕ) → ℝ)
    (bound : ∀ i ∈ L, ∀ j ∈ L, let D := blocks (d i) (d j); |g D-h D| ≤ e D) :
    |quadratic L d w g - quadratic L d w h| ≤ quadratic L d (fun i => |w i|) e := by
  classical
  unfold quadratic
  rw [← sum_sub_distrib]
  simp_rw [← sum_sub_distrib,← mul_sub]
  apply (abs_sum_le_sum_abs ..).trans
  apply sum_le_sum
  intro i hi
  apply (abs_sum_le_sum_abs ..).trans
  apply sum_le_sum
  intro j hj
  simpa only [abs_mul] using mul_le_mul_of_nonneg_left (bound i hi j hj) (abs_nonneg (w i*w j))

theorem first_moment {ι : Type*} (F : Finset ℕ) (W X Y : ℕ) (L : Finset ι)
    (d : ι → ℕ → ℕ) (w : ι → ℝ) (xy : X≤Y) (wp : 0<W)
    (cw : Covered F W) (ap : ∀ a ∈ F, 0<a)
    (dp : ∀ i ∈ L, ∀ a ∈ F, 0<d i a) (cop : ∀ i ∈ L, ∀ a ∈ F, (d i a).Coprime W) :
    |moment (Ioc X Y) F W L d w - quadratic L d w (firstMain F W X Y)| ≤
      (∑ i ∈ L, |w i|)^2 := by
  rw [expand]
  have bound (i : ι) (hi : i ∈ L) (j : ι) (hj : j ∈ L) := row_error xy wp cw ap
    (D := blocks (d i) (d j))
    (fun a ha => Nat.pos_of_ne_zero (Nat.lcm_ne_zero (dp i hi a ha).ne' (dp j hj a ha).ne'))
    (fun a ha => ((cop i hi a ha).mul_left (cop j hj a ha)).of_dvd_left
      (Nat.lcm_dvd (dvd_mul_right ..) (dvd_mul_left ..)))
  simpa [quadratic,sq,sum_mul_sum] using compare L d w _ _ (fun _ => 1) bound

#print axioms first_moment
end EgyptianWindow.AffineCRT

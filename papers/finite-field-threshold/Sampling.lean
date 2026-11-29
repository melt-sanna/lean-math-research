import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace AxisThreshold
open Finset
noncomputable section
open scoped Classical
variable (F : Type*) [Field F] [Fintype F]
abbrev Vec (r : ℕ) := Fin r → F
def independent {n r} (v : Fin n → Vec F r) (S : Finset (Fin n)) :=
  LinearIndependent F (fun i : S => v i)
def selections {n r} (v : Fin n → Vec F r) : Finset (Finset (Fin n)) := by
  classical exact ((univ : Finset (Fin n)).powersetCard r).filter (independent F v)

private theorem fraction (q r j : ℕ) (hq : 2 ≤ q) (hj : j ≤ r) :
    (r-j+1)*(q^r)^j ≤ (r+1)*∏ i ∈ range j, (q^r-q^i) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hj' : j ≤ r := by omega
    have hp : q^j ≤ q^r := Nat.pow_le_pow_right (by omega) hj'
    have he : (r-j+1)*q^j ≤ q^r := calc
      _ ≤ q^(r-j)*q^j := by
        exact Nat.mul_le_mul_right _ (Nat.lt_pow_self (n := r-j) (a := q) (by omega))
      _ = _ := by rw [←pow_add,Nat.sub_add_cancel hj']
    have hd : (r-j)*(q^r) ≤ (r-j+1)*(q^r-q^j) := by
      have hz := Nat.sub_add_cancel hp
      nlinarith only [he,hz,congrArg (fun z : ℕ => (r-j+1)*z) hz]
    rw [prod_range_succ,pow_succ,←Nat.mul_assoc]
    have hs : r-(j+1)+1 = r-j := by omega
    rw [hs]
    calc
      _ = (r-j)*q^r*(q^r)^j := by ring
      _ ≤ ((r-j+1)*(q^r-q^j))*(q^r)^j := Nat.mul_le_mul_right _ hd
      _ = ((r-j+1)*(q^r)^j)*(q^r-q^j) := by ring
      _ ≤ _ := by simpa [Nat.mul_assoc] using Nat.mul_le_mul_right (q^r-q^j) (ih hj')

private theorem invertible_count (r : ℕ) :
    (Fintype.card (Vec F r))^r ≤
    (r+1)*Nat.card {v : Fin r → Vec F r // LinearIndependent F v} := by
  have fr : Module.finrank F (Vec F r) = r := by simp [Vec]
  rw [card_linearIndependent (show r ≤ Module.finrank F (Vec F r) by omega),fr]
  simp only [Vec,Fintype.card_pi,Fintype.card_fin,prod_const,card_univ]
  rw [Fin.prod_univ_eq_prod_range (fun i => (Fintype.card F)^r - (Fintype.card F)^i)]
  simpa using fraction (Fintype.card F) r r (Fintype.one_lt_card) le_rfl

private theorem fixed_slice {n r} (S : Finset (Fin n)) (hs : S.card = r) :
    Fintype.card (Fin n → Vec F r) ≤
    (r+1) * (∑ v : Fin n → Vec F r, (if independent F v S then 1 else 0 : ℕ)) := by
  classical
  let J := {i : Fin n // i ∉ S}
  let E := Equiv.piEquivPiSubtypeProd (fun i : Fin n => i ∈ S) (fun _ => (Vec F r))
  let e : S ≃ Fin r := Fintype.equivFinOfCardEq (by simpa using hs)
  have counts : Nat.card {v : S → (Vec F r) // LinearIndependent F v} =
      Nat.card {v : Fin r → (Vec F r) // LinearIndependent F v} := by
    apply Nat.card_congr
    exact { toFun := fun v => ⟨v.1 ∘ e.symm,v.2.comp e.symm e.symm.injective⟩
            invFun := fun v => ⟨v.1 ∘ e,v.2.comp e e.injective⟩
            left_inv := fun v => by ext i; simp
            right_inv := fun v => by ext i; simp }
  have countInd : (∑ v : S → (Vec F r), (if LinearIndependent F v then 1 else 0 : ℕ)) =
      Nat.card {v : S → (Vec F r) // LinearIndependent F v} := by
    rw [Nat.card_eq_fintype_card,Fintype.card_subtype]; simp only [Finset.sum_boole,Nat.cast_id]
  have hsum : (∑ v : Fin n → (Vec F r), (if independent F v S then 1 else 0 : ℕ)) =
      (∑ v : S → (Vec F r), (if LinearIndependent F v then 1 else 0 : ℕ)) * Fintype.card (J → (Vec F r)) := by
    rw [← E.symm.sum_comp,Fintype.sum_prod_type]
    change (∑ u : S → (Vec F r), ∑ v : J → (Vec F r),
        (if independent F (E.symm (u,v)) S then 1 else 0 : ℕ)) = _
    rw [sum_mul]; apply sum_congr rfl; intro u _
    have h (v : J → (Vec F r)) : independent F (E.symm (u,v)) S ↔ LinearIndependent F u := by
      unfold independent
      have z : (fun i : S => E.symm (u,v) i) = u := by
        funext i
        change (if h : (i : Fin n) ∈ S then u ⟨i,h⟩ else v ⟨i,h⟩) = u i
        simp [i.property]
      rw [z]
    simp_rw [h]; simp [mul_comm]
  rw [hsum,countInd,counts,Fintype.card_congr E,Fintype.card_prod]
  have he : Fintype.card (S → (Vec F r)) = (Fintype.card (Vec F r))^r := by simp [hs]
  rw [he,←Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ (invertible_count F r)

theorem many_bases (n r : ℕ) : ∃ v : Fin n → Vec F r,
    n.choose r ≤ (r+1)*(selections F v).card := by
  classical
  let U := (univ : Finset (Fin n)).powersetCard r
  have h : ∑ _S ∈ U, Fintype.card (Fin n → Vec F r) ≤
      ∑ S ∈ U, (r+1)*∑ v : (Fin n → Vec F r), (if independent F v S then 1 else 0 : ℕ) := by
    apply sum_le_sum; intro S hS
    exact fixed_slice F S (mem_powersetCard.mp hS).2
  have sz : U.card = n.choose r := by simp [U]
  simp only [sum_const,nsmul_eq_mul,sz] at h
  simp_rw [mul_sum] at h
  rw [sum_comm] at h
  have row (v : (Fin n → Vec F r)) : ∑ S ∈ U, (r+1)*(if independent F v S then 1 else 0 : ℕ) =
      (r+1)*(selections F v).card := by
    rw [←Finset.mul_sum]; simp only [selections,U,Finset.sum_boole,Nat.cast_id]
  simp_rw [row] at h
  apply Classical.byContradiction; intro hn
  push Not at hn
  have hh := Finset.sum_lt_sum_of_nonempty (s := (univ : Finset (Fin n → Vec F r))) univ_nonempty
    (fun v _ => hn v)
  simp only [sum_const,nsmul_eq_mul,card_univ] at hh
  rw [Nat.mul_comm] at hh
  exact (not_lt_of_ge h) hh

end
end AxisThreshold

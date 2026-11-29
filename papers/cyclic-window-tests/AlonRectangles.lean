import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

open Finset
open scoped Pointwise

namespace AlonRectangles

private theorem count_indicator {Ω : Type*} [DecidableEq Ω] (D E : Finset Ω) (he : E ⊆ D) :
    (∑ z ∈ D, if z ∈ E then (1 : ℝ) else 0) = (E.card : ℝ) := by
  rw [←sum_filter]
  have h : D.filter (· ∈ E) = E := by ext z; simp; exact fun hz => he hz
  simp [h]

private theorem count_pair {Ω : Type*} [DecidableEq Ω] (D E F : Finset Ω) (he : E ⊆ D) :
    (∑ z ∈ D, (if z ∈ E then (1 : ℝ) else 0)*(if z ∈ F then 1 else 0)) =
      ((E ∩ F).card : ℝ) := by
  rw [←count_indicator D (E ∩ F) (fun _ h => he (mem_inter.mp h).1)]
  apply sum_congr rfl
  intro z _
  by_cases hz : z ∈ E <;> by_cases hz' : z ∈ F <;> simp [hz,hz']

/-- Finite second-moment bound for a union of events of equal probability
with distinct-pair probability at most the square of that probability. -/
theorem union_lower {ι Ω : Type*} [DecidableEq ι] [DecidableEq Ω]
    (I : Finset ι) (D : Finset Ω) (E : ι → Finset Ω) (w : ℝ)
    (hd : 0 < D.card) (hw : 0 < w)
    (one : ∀ i ∈ I, ((E i).card : ℝ) = D.card*w)
    (two : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → (((E i) ∩ (E j)).card : ℝ) ≤ D.card*w^2) :
    (D.card : ℝ)*((I.card : ℝ)*w)/(1+(I.card : ℝ)*w) ≤ ((I.biUnion E).card : ℝ) := by
  classical
  let U := I.biUnion E
  let Z (z : Ω) : ℝ := ∑ i ∈ I, if z ∈ E i then 1 else 0
  have sub : ∀ i ∈ I, E i ⊆ U := fun i hi z hz => mem_biUnion.mpr ⟨i,hi,hz⟩
  have h1 : (∑ z ∈ U, Z z) = I.card*(D.card*w) := by
    unfold Z
    rw [sum_comm]
    calc
      _ = ∑ _i ∈ I, (D.card:ℝ)*w := sum_congr rfl (fun i hi =>
        (count_indicator U _ (sub i hi)).trans (one i hi))
      _ = _ := by simp
  have h2 : (∑ z ∈ U, Z z ^ 2) ≤ I.card*(D.card*w+I.card*(D.card*w^2)) := by
    calc
      _ = ∑ i ∈ I, ∑ j ∈ I, (((E i) ∩ (E j)).card : ℝ) := by
        unfold Z
        simp only [sq,sum_mul,mul_sum]
        rw [sum_comm]
        apply sum_congr rfl
        intro i hi
        rw [sum_comm]
        exact sum_congr rfl (fun j _ => by simpa only [mul_comm] using count_pair U (E i) (E j) (sub i hi))
      _ ≤ ∑ _i ∈ I, (D.card*w+I.card*(D.card*w^2)) := by
        apply sum_le_sum
        intro i hi
        rw [←sum_erase_add _ _ hi]
        simp only [inter_self,one i hi]
        have hn := sum_le_sum (s := I.erase i) (fun j hj =>
          two i hi j (mem_erase.mp hj).2 (mem_erase.mp hj).1.symm)
        have hc : ((I.erase i).card : ℝ) ≤ I.card := by exact_mod_cast card_le_card (erase_subset i I)
        simp only [sum_const,nsmul_eq_mul] at hn
        have := mul_le_mul_of_nonneg_right hc (show 0 ≤ (D.card:ℝ)*w^2 by positivity)
        linarith
      _ = _ := by simp
  have cs := sum_mul_sq_le_sq_mul_sq (R := ℝ) U (fun _ => 1) Z
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at cs
  rw [h1] at cs
  have bound := cs.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
  by_cases hI : I.card=0
  · simp [hI]
  · have pos : 0 < (I.card:ℝ)*D.card*w := by positivity
    apply (div_le_iff₀ (by positivity)).mpr
    apply le_of_mul_le_mul_left (a := (I.card:ℝ)*D.card*w) _ pos
    calc
      _ = (I.card*(D.card*w))^2 := by ring
      _ ≤ _ := bound
      _ = _ := by ring

#print axioms union_lower

private def inc {α : Type*} [DecidableEq α] (A : Finset α) (k : ℕ) (a : α) :=
  (A.powersetCard k).filter (fun X => a ∈ X)

private theorem inc_single {α : Type*} [DecidableEq α] (A : Finset α) {a : α} (ha : a ∈ A)
    {k : ℕ} (hk : 0 < k) (hs : k ≤ A.card) :
    ((inc A k a).card : ℝ) = (A.powersetCard k).card*((k:ℝ)/A.card) := by
  have hsub : {a} ⊆ A := singleton_subset_iff.mpr ha
  have hc := card_filter_powersetCard_subset {a} A k hsub (by simpa using (show 1 ≤ k by omega))
  simp only [singleton_subset_iff,card_singleton] at hc
  have hsk : 0 < A.card := by omega
  have eq := Nat.add_one_mul_choose_eq (A.card-1) (k-1)
  rw [show A.card-1+1=A.card by omega,show k-1+1=k by omega] at eq
  rw [show (inc A k a).card = _ from hc,card_powersetCard,←mul_div_assoc]
  apply (eq_div_iff (by positivity)).mpr
  exact_mod_cast (Nat.mul_comm _ _).trans eq

private theorem inc_double {α : Type*} [DecidableEq α] (A : Finset α) {a b : α}
    (ha : a ∈ A) (hb : b ∈ A) (hab : a ≠ b) {k : ℕ} (hk : 2 ≤ k) (hs : k ≤ A.card) :
    (((inc A k a) ∩ (inc A k b)).card : ℝ) ≤ (A.powersetCard k).card*((k:ℝ)/A.card)^2 := by
  have hsub : {a,b} ⊆ A := insert_subset ha (singleton_subset_iff.mpr hb)
  have hc := card_filter_powersetCard_subset {a,b} A k hsub (by simpa [hab] using hk)
  have he : inc A k a ∩ inc A k b = (A.powersetCard k).filter ({a,b} ⊆ ·) := by
    ext X
    simp [inc,insert_subset_iff,and_assoc,and_left_comm,and_comm]
  rw [he,hc,card_pair hab,card_powersetCard]
  have H1 := Nat.add_one_mul_choose_eq (A.card-1) (k-1)
  have H2 := Nat.add_one_mul_choose_eq (A.card-2) (k-2)
  rw [show A.card-1+1=A.card by omega,show k-1+1=k by omega] at H1
  rw [show A.card-2+1=A.card-1 by omega,show k-2+1=k-1 by omega] at H2
  have hs' : (1:ℝ) < A.card := by exact_mod_cast (show 1 < A.card by omega)
  have hk' : (k:ℝ) ≤ A.card := by exact_mod_cast hs
  have h1 : (A.card:ℝ)*((A.card-1).choose (k-1):ℝ) = (A.card.choose k:ℝ)*k := by exact_mod_cast H1
  have h2 : ((A.card:ℝ)-1)*((A.card-2).choose (k-2):ℝ) =
      ((A.card-1).choose (k-1):ℝ)*((k:ℝ)-1) := by
    have hh : ((A.card-1:ℕ):ℝ)*((A.card-2).choose (k-2):ℝ) =
        ((A.card-1).choose (k-1):ℝ)*((k-1:ℕ):ℝ) := by exact_mod_cast H2
    simpa only [Nat.cast_sub (by omega : 1 ≤ A.card),Nat.cast_sub (by omega : 1 ≤ k),Nat.cast_one] using hh
  rw [div_pow,←mul_div_assoc]
  apply (le_div_iff₀ (by positivity)).mpr
  apply le_of_mul_le_mul_left (a := (A.card:ℝ)-1) _ (by linarith)
  calc
    _ = ((A.card:ℝ)*((A.card-1).choose (k-1):ℝ))*((k:ℝ)-1)*A.card := by
      linear_combination (A.card:ℝ)^2*h2
    _ = (A.card.choose k:ℝ)*k*((k:ℝ)-1)*A.card := by rw [h1]
    _ ≤ ((A.card:ℝ)-1)*((A.card.choose k:ℝ)*(k:ℝ)^2) := by
      nlinarith [mul_nonneg (show 0 ≤ (A.card.choose k:ℝ)*k by positivity) (sub_nonneg.mpr hk')]

/-- The first coordinates of all ordered representations of g in A+A. -/
def reps {G : Type*} [AddCommGroup G] [DecidableEq G] (A : Finset G) (g : G) :=
  A.filter (fun a => g-a ∈ A)

private theorem rectangle_point {G : Type*} [AddCommGroup G] [DecidableEq G]
    (A : Finset G) (g : G) {k : ℕ} (hk : 2 ≤ k) (hs : k ≤ A.card) :
    let C := A.powersetCard k
    let D := C ×ˢ C
    let r : ℝ := (reps A g).card
    (D.card : ℝ)*r/(r+((A.card:ℝ)/k)^2) ≤ ((D.filter (fun z => g ∈ z.1+z.2)).card : ℝ) := by
  classical
  let C := A.powersetCard k
  let D := C ×ˢ C
  let I := reps A g
  let E (a : G) := inc A k a ×ˢ inc A k (g-a)
  let v := (k:ℝ)/A.card
  have hk' : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hs' : (0:ℝ) < A.card := by exact_mod_cast (show 0 < A.card by omega)
  have hv : 0 < v := div_pos hk' hs'
  have hC : 0 < C.card := by dsimp only [C]; rw [card_powersetCard]; exact Nat.choose_pos hs
  have hD : 0 < D.card := by dsimp [D]; simpa only [card_product] using Nat.mul_pos hC hC
  have one (a : G) (ha : a ∈ I) : ((E a).card : ℝ) = D.card*v^2 := by
    obtain ⟨hx,hy⟩ := mem_filter.mp ha
    dsimp only [E,D,C,v]
    simp only [card_product,Nat.cast_mul,inc_single A hx (by omega : 0 < k) hs,
      inc_single A hy (by omega : 0 < k) hs]
    ring
  have two (a : G) (ha : a ∈ I) (b : G) (hb : b ∈ I) (hab : a ≠ b) :
      (((E a) ∩ (E b)).card : ℝ) ≤ D.card*(v^2)^2 := by
    obtain ⟨hx,hy⟩ := mem_filter.mp ha
    obtain ⟨hx',hy'⟩ := mem_filter.mp hb
    have ne : g-a ≠ g-b := fun hh => hab (sub_right_inj.mp hh)
    have eqn : E a ∩ E b =
        (inc A k a ∩ inc A k b) ×ˢ (inc A k (g-a) ∩ inc A k (g-b)) := by
      ext z; simp [E,and_assoc,and_left_comm]
    rw [eqn,card_product,Nat.cast_mul]
    calc
      _ ≤ _ := mul_le_mul (inc_double A hx hx' hab hk hs) (inc_double A hy hy' ne hk hs)
        (by positivity) (by positivity)
      _ = _ := by simp only [D,C,v,card_product,Nat.cast_mul]; ring
  have H := union_lower I D E (v^2) hD (sq_pos_of_pos hv) one two
  have hsub : I.biUnion E ⊆ D.filter (fun z => g ∈ z.1+z.2) := by
    intro z hz
    obtain ⟨a,_,ha⟩ := mem_biUnion.mp hz
    obtain ⟨h1,h2⟩ := mem_product.mp ha
    obtain ⟨hX,hx⟩ := mem_filter.mp h1
    obtain ⟨hY,hy⟩ := mem_filter.mp h2
    exact mem_filter.mpr ⟨mem_product.mpr ⟨hX,hY⟩,mem_add.mpr ⟨a,hx,g-a,hy,by simp⟩⟩
  change (D.card:ℝ)*I.card/(I.card+((A.card:ℝ)/k)^2) ≤ _
  calc
    _ = (D.card:ℝ)*(I.card*v^2)/(1+I.card*v^2) := by
      dsimp only [v]
      field_simp
      ring
    _ ≤ _ := H
    _ ≤ _ := by exact_mod_cast card_le_card hsub

/-- Bound truncated representation mass using only sums of fixed-size
subsets of A. The two samples range independently through k-subsets. -/
theorem rectangle_mass {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]
    (A : Finset G) {k : ℕ} (hk : 2 ≤ k) (hs : k ≤ A.card) (B : ℝ)
    (small : ∀ X ∈ A.powersetCard k, ∀ Y ∈ A.powersetCard k, ((X+Y).card : ℝ) ≤ B) :
    (∑ g : G, (↑(reps A g).card : ℝ) / ((reps A g).card+((A.card:ℝ)/k)^2)) ≤ B := by
  classical
  let C := A.powersetCard k
  let D := C ×ˢ C
  have hC : 0 < C.card := by dsimp only [C]; rw [card_powersetCard]; exact Nat.choose_pos hs
  have hD : 0 < (D.card:ℝ) := by
    exact_mod_cast (show 0 < D.card by simpa only [D,card_product] using Nat.mul_pos hC hC)
  apply le_of_mul_le_mul_left (a := (D.card:ℝ)) _ hD
  rw [mul_sum]
  calc
    _ ≤ ∑ g : G, ((D.filter (fun z => g ∈ z.1+z.2)).card:ℝ) :=
      sum_le_sum fun g _ => by simpa only [mul_div_assoc] using rectangle_point A g hk hs
    _ = ∑ z ∈ D, ∑ g : G, if g ∈ z.1+z.2 then (1:ℝ) else 0 := by
      rw [sum_comm]
      apply sum_congr rfl
      intro g _
      simp only [←sum_filter,sum_const,nsmul_eq_mul,mul_one]
    _ = ∑ z ∈ D, ((z.1+z.2).card:ℝ) := sum_congr rfl
      (fun z _ => count_indicator univ _ (subset_univ _))
    _ ≤ _ := (sum_le_sum (s := D) (fun z hz =>
      small _ (mem_product.mp hz).1 _ (mem_product.mp hz).2)).trans_eq (by simp)

#print axioms rectangle_mass

end AlonRectangles

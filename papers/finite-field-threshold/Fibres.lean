import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Tactic.Ring
open Finset
namespace FieldThreshold
variable {α R : Type*} [DecidableEq α] [CommSemiring R]

/-- Collapse a parallel pair over each index. The weight can depend on the
entire projection, including its rank in an arbitrary represented matroid. -/
theorem sum_fibres (U : Finset α) (w : R) (g : Finset α → R) :
    (∑ S ∈ (U ×ˢ (univ : Finset Bool)).powerset,
      g (S.image Prod.fst) * w^(S.card - (S.image Prod.fst).card)) =
    ∑ A ∈ U.powerset, g A * (2+w)^A.card := by
  induction U using Finset.induction_on generalizing g with
  | empty => simp
  | @insert a U hau ih =>
    let V := U ×ˢ (univ : Finset Bool)
    have hex : insert a U ×ˢ (univ : Finset Bool) =
        insert (a,false) (insert (a,true) V) := by
      ext ⟨i,b⟩
      cases b <;> simp [V]
    have hT : (a,true) ∉ V := by simp [V,hau]
    have hF : (a,false) ∉ insert (a,true) V := by simp [V,hau]
    let G := fun S : Finset (α × Bool) => g (S.image Prod.fst)*w^(S.card-(S.image Prod.fst).card)
    let H := fun S : Finset (α × Bool) =>
      (g (insert a (S.image Prod.fst)) * (2+w))*w^(S.card-(S.image Prod.fst).card)
    have collapse (S : Finset (α × Bool)) (hs : S ∈ V.powerset) :
        G (insert (a,true) S) + (G (insert (a,false) S) + G (insert (a,false) (insert (a,true) S))) = H S := by
      have hsub := mem_powerset.mp hs
      have hnot (b : Bool) : (a,b) ∉ S := fun h => hau (mem_product.mp (hsub h)).1
      have hnot' : (a,false) ∉ insert (a,true) S := by simp [hnot]
      have ha : a ∉ S.image Prod.fst := by
        rintro h
        obtain ⟨⟨i,b⟩,hi,rfl⟩ := mem_image.mp h
        exact hnot b hi
      have hc : (S.image Prod.fst).card ≤ S.card := card_image_le
      simp only [G,H,image_insert,insert_idem,card_insert_of_notMem (hnot _),
        card_insert_of_notMem hnot',card_insert_of_notMem ha,Nat.add_sub_add_right]
      rw [show S.card + 1 - (S.image Prod.fst).card = S.card - (S.image Prod.fst).card + 1 by omega,pow_succ]
      ring
    rw [hex]
    change (∑ S ∈ (insert (a,false) (insert (a,true) V)).powerset, G S) = _
    rw [sum_powerset_insert hF,sum_powerset_insert hT,sum_powerset_insert hT,add_assoc,
      ←sum_add_distrib,←sum_add_distrib,sum_congr rfl collapse]
    change (∑ S ∈ (U ×ˢ univ).powerset, _) + (∑ S ∈ (U ×ˢ univ).powerset, _) = _
    rw [ih g, ih (fun A => g (insert a A)*(2+w)),sum_powerset_insert hau]
    congr 1
    apply sum_congr rfl
    intro A hA
    have ha : a ∉ A := fun h => hau (mem_powerset.mp hA h)
    rw [card_insert_of_notMem ha,pow_succ]
    ring
end FieldThreshold

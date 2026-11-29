import RoundStep

open Finset Real RoundGraph RoundHits RoundStep
namespace Nibble
variable {V J : Type*} [Fintype V] [DecidableEq V]

/-- An independent set simultaneously containing a pair from every requested matching. -/
theorem iterate (C : ℕ) (n : ℝ) (D z u r a ε β : ℕ → ℝ) (k : ℕ)
    (schedule : ∀ i < k, Budget C (D i) (D (i+1)) (z i) (z (i+1)) (u i) (u (i+1))
      (r i) (a i) (ε i) (β i) n) (finish : u k < 1)
    (hn : (Fintype.card V : ℝ) ≤ n) (t i : ℕ) (time : i+t=k)
    (H : V → Finset V) (I : Finset J) (E : J → Finset (Finset V))
    (symm : ∀ x y, x ∈ H y ↔ y ∈ H x)
    (codeg : ∀ x y, x ≠ y → (H x ∩ H y).card ≤ C)
    (size : ∀ g ∈ I, ∀ P ∈ E g, P.card = 2)
    (matchings : ∀ g ∈ I, ∀ P ∈ E g, ∀ Q ∈ E g, P ≠ Q → Disjoint P Q)
    (nonedge : ∀ g ∈ I, ∀ P ∈ E g, ∀ x ∈ P, ∀ y ∈ P, y ∉ H x)
    (deg : ∀ v, ((H v).card:ℝ) ≤ D i)
    (large : ∀ g ∈ I, z i ≤ ((E g).card:ℝ))
    (hI : (I.card:ℝ) ≤ n) (hu : (I.card:ℝ) ≤ u i) :
    ∃ A : Finset V, (∀ x ∈ A, ∀ y ∈ A, y ∉ H x) ∧ ∀ g ∈ I, covered (E g) A := by
  classical
  induction t generalizing i H I E with
  | zero =>
    have hi : i = k := by omega
    have small : (I.card:ℝ) < 1 := hu.trans_lt (hi ▸ finish)
    have small' : I.card < 1 := by exact_mod_cast small
    have empty : I = ∅ := card_eq_zero.mp (by omega)
    subst I
    exact ⟨∅,by simp,by simp⟩
  | succ t ih =>
    obtain ⟨S,hD,hz,hu'⟩ := step H I E C symm codeg size matchings nonedge
      (schedule i (by omega)) deg large hn hI hu
    let W := free H ∅ S
    let B := chosen H S
    let L := pending I E B
    let H' (x : V) := if x ∈ W then H x ∩ W else ∅
    let E' (g : J) := (E g).filter (fun P => P ⊆ W)
    have hm {x y : V} : y ∈ H' x ↔ x ∈ W ∧ y ∈ H x ∧ y ∈ W := by
      by_cases hx : x ∈ W <;> simp [H',hx]
    have hsub (x : V) : H' x ⊆ H x := fun y hy => (hm.mp hy).2.1
    have lsub : L ⊆ I := filter_subset _ _
    have esub (g : J) : E' g ⊆ E g := filter_subset _ _
    have deg' (v : V) : ((H' v).card:ℝ) ≤ D (i+1) := by
      have hs : H' v ⊆ H v ∩ W := fun y hy => mem_inter.mpr (hm.mp hy).2
      exact (Nat.cast_le.mpr (card_le_card hs)).trans (hD v)
    obtain ⟨A,indA,covA⟩ := ih (i+1) (by omega) H' L E'
      (fun x y => by rw [hm,hm,symm]; tauto)
      (fun x y hxy => (card_le_card (inter_subset_inter (hsub x) (hsub y))).trans (codeg x y hxy))
      (fun g hg P hp => size g (lsub hg) P (esub g hp))
      (fun g hg P hp Q hq => matchings g (lsub hg) P (esub g hp) Q (esub g hq))
      (fun g hg P hp x hx y hy hxy => nonedge g (lsub hg) P (esub g hp) x hx y hy (hsub x hxy))
      deg' (fun g hg => hz g (lsub hg)) ((Nat.cast_le.mpr (card_le_card lsub)).trans hI) hu'.le
    refine ⟨B ∪ (A ∩ W),?_,?_⟩
    · intro x hx y hy
      rcases mem_union.mp hx with hx | hx <;> rcases mem_union.mp hy with hy | hy
      · exact independent H S x hx y hy
      · exact fun h => separated H S y (mem_inter.mp hy).2 x hx ((symm y x).mp h)
      · exact separated H S x (mem_inter.mp hx).2 y hy
      · exact fun h => indA x (mem_inter.mp hx).1 y (mem_inter.mp hy).1
          (hm.mpr ⟨(mem_inter.mp hx).2,h,(mem_inter.mp hy).2⟩)
    · intro g hg
      by_cases old : covered (E g) B
      · obtain ⟨P,hP,hB⟩ := old
        exact ⟨P,hP,fun x hx => mem_union_left _ (hB hx)⟩
      · have hL : g ∈ L := mem_filter.mpr ⟨hg,old⟩
        obtain ⟨P,hP,hA⟩ := covA g hL
        obtain ⟨hE,hW⟩ := mem_filter.mp hP
        exact ⟨P,hE,fun x hx => mem_union_right _ (mem_inter.mpr ⟨hA hx,hW hx⟩)⟩

#print axioms iterate
end Nibble

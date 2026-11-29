import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

open Finset
open scoped Pointwise

namespace AlonCounting

/-- An exact finite union bound. A tuple missing any single test set has
all its coordinates in that set's complement. -/
theorem exists_hitting {G ι : Type*} [Fintype G] [DecidableEq G] (J : Finset ι)
    (tests : ι → Finset G) (m : ℕ)
    (budget : (∑ i ∈ J, (Fintype.card G - (tests i).card)^m) < (Fintype.card G)^m) :
    ∃ F : Finset G, F.card ≤ m ∧ ∀ i ∈ J, ¬Disjoint F (tests i) := by
  classical
  let miss (i : ι) : Finset (Fin m → G) := Fintype.piFinset (fun _ => (tests i)ᶜ)
  have hc (i : ι) : (miss i).card = (Fintype.card G - (tests i).card)^m := by simp [miss,card_compl]
  have hlt : (J.biUnion miss).card < Fintype.card (Fin m → G) := by
    calc
      _ ≤ _ := card_biUnion_le
      _ = _ := sum_congr rfl (fun i _ => hc i)
      _ < _ := by simpa using budget
  have hex : ∃ f, f ∉ J.biUnion miss := by
    by_contra! h
    exact (card_lt_iff_ne_univ _).mp hlt (eq_univ_of_forall h)
  obtain ⟨f,hf⟩ := hex
  refine ⟨univ.image f,card_image_le.trans (by simp),?_⟩
  intro i hi hd
  apply hf (mem_biUnion.mpr ⟨i,hi,?_⟩)
  apply Fintype.mem_piFinset.mpr
  intro j
  exact mem_compl.mpr (Finset.disjoint_left.mp hd (mem_image.mpr ⟨j,mem_univ _,rfl⟩))

/-- With a bound on all roots avoiding a first forbidden set, compare the
number of possible additional holes against the total number of such roots. -/
theorem count_to_obstruction {G : Type*} [Fintype G] [DecidableEq G] [AddCommGroup G]
    (F : Finset G) (s b : ℕ) (small : ∀ A : Finset G, Disjoint F (A+A) → A.card < s)
    (more : (∑ i ∈ range s, (Fintype.card G).choose i) <
      (Fintype.card G - F.card).choose b) :
    ∃ T : Finset G, T.card ≤ F.card+b ∧ ∀ A : Finset G, A+A ≠ Tᶜ := by
  classical
  let candidates : Finset (Finset G) := (range s).biUnion (fun i => univ.powersetCard i)
  let extra := Fᶜ.powersetCard b
  have hc : candidates.card ≤ ∑ i ∈ range s, (Fintype.card G).choose i := by
    exact (card_biUnion_le).trans_eq (by simp)
  have he : extra.card = (Fintype.card G-F.card).choose b := by simp [extra,card_compl]
  let outputs := candidates.image (fun A => (A+A)ᶜ \ F)
  have hlt : outputs.card < extra.card := card_image_le.trans_lt (hc.trans_lt (more.trans_eq he.symm))
  have hx : ∃ X ∈ extra, X ∉ outputs := by
    by_contra! h
    exact (not_le_of_gt hlt) (card_le_card h)
  obtain ⟨X,hX,hn⟩ := hx
  obtain ⟨hXF,hb⟩ := mem_powersetCard.mp hX
  refine ⟨F ∪ X,(card_union_le ..).trans_eq (by rw [hb]),?_⟩
  intro A hA
  have hD : Disjoint F (A+A) := by
    apply Finset.disjoint_left.mpr
    intro a ha h
    rw [hA] at h
    exact (mem_compl.mp h) (mem_union_left _ ha)
  have hCA : A ∈ candidates := mem_biUnion.mpr ⟨A.card,mem_range.mpr (small A hD),
    mem_powersetCard.mpr ⟨subset_univ _,rfl⟩⟩
  apply hn (mem_image.mpr ⟨A,hCA,?_⟩)
  rw [hA,compl_compl]
  ext x
  simp only [mem_sdiff,mem_union]
  constructor
  · rintro ⟨h | h,hh⟩
    · exact (hh h).elim
    · exact h
  · intro h
    exact ⟨Or.inr h,mem_compl.mp (hXF h)⟩

#print axioms exists_hitting
#print axioms count_to_obstruction

end AlonCounting

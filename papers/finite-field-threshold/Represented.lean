import Dense
import Results.TutteThreshold.Solution.Bridge
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

open Matroid Finset Submodule
open Results.TutteThreshold AxisThreshold
namespace FieldThreshold
noncomputable section
open scoped Classical
variable (F : Type*) [Field F]

def Representable {α : Type*} (M : Matroid α) :=
  ∃ d : ℕ, ∃ v : α → Vec F d, ∀ I ⊆ M.E, M.Indep I ↔ LinearIndepOn F v I

private theorem indep_dimension {α : Type*} [Fintype α] {r : ℕ} {v : α → Vec F r}
    {I : Set α} (h : LinearIndepOn F v I) :
    Module.finrank F (span F (v '' I)) = I.ncard := by
  classical
  rw [Set.image_eq_range]
  exact (finrank_span_eq_card h).trans (Set.fintypeCard_eq_ncard I)

def core {α : Type*} [Fintype α] {r : ℕ} (v : α → Vec F r) : Matroid α :=
  (IndepMatroid.ofFinite (E := Set.univ) Set.finite_univ (LinearIndepOn F v)
    (linearIndepOn_empty F v) (fun _ _ h hsub => h.mono hsub)
    (by
      classical
      intro I J hi hj hc
      have hex : ∃ e ∈ J, v e ∉ span F (v '' I) := by
        by_contra! hn
        have hle : span F (v '' J) ≤ span F (v '' I) :=
          span_le.mpr (by rintro _ ⟨j,hj',rfl⟩; exact hn j hj')
        have hdim := Submodule.finrank_mono hle
        rw [indep_dimension F hi,indep_dimension F hj] at hdim
        omega
      obtain ⟨e,he,hv⟩ := hex
      exact ⟨e,he,fun h => hv (subset_span ⟨e,h,rfl⟩),
        linearIndepOn_insert_iff.mpr ⟨hi,fun h => (hv h).elim⟩⟩)
    (fun _ _ => Set.subset_univ _)).matroid

def doubled {n r} (v : Fin n → Vec F r) : Matroid (Fin n × Bool) :=
  (core F v).comap Prod.fst

theorem doubled_rep {n r} (v : Fin n → Vec F r) : Representable F (doubled F v) := by
  refine ⟨r,v ∘ Prod.fst,fun I _ => ?_⟩
  change LinearIndepOn F v (Prod.fst '' I) ∧ Set.InjOn Prod.fst I ↔ _
  constructor
  · rintro ⟨hi,hj⟩; exact hi.comp_of_image hj
  · intro h; exact ⟨h.image_of_comp _ _,fun _ ha _ hb he => h.injOn ha hb (congrArg v he)⟩

theorem core_ground {n r} (v : Fin n → Vec F r) : (core F v).E = Set.univ := rfl
theorem doubled_ground {n r} (v : Fin n → Vec F r) : (doubled F v).E = Set.univ := rfl

theorem core_rank {n r} (v : Fin n → Vec F r) (hb : (selections F v).Nonempty) :
    (core F v).eRank.toNat = r := by
  classical
  suffices he : (core F v).eRk Set.univ = (r : ℕ∞) by
    rw [eRank_def,core_ground,he,ENat.toNat_coe]
  apply le_antisymm
  · apply eRk_le_iff.mpr
    intro I _ hi
    change LinearIndepOn F v I at hi
    have hcard : I.ncard ≤ r := by
      rw [←Set.fintypeCard_eq_ncard I]
      simpa only [Vec,Module.finrank_pi, Fintype.card_fin] using LinearIndependent.fintype_card_le_finrank hi
    rw [← (Set.toFinite I).cast_ncard_eq]
    exact_mod_cast hcard
  · obtain ⟨S,hS⟩ := hb
    obtain ⟨hcard,hind⟩ := mem_filter.mp hS
    apply le_eRk_iff.mpr
    refine ⟨S,Set.subset_univ _,hind,?_⟩
    rw [Set.encard_coe_eq_coe_finsetCard,(mem_powersetCard.mp hcard).2]

end
end FieldThreshold

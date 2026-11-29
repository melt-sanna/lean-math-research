import Fibres
import Represented
import RankAxes
open Finset Matroid
open Results.TutteThreshold AxisThreshold
namespace FieldThreshold
noncomputable section
open scoped Classical
variable (F : Type*) [Field F] {n r : ℕ} (v : Fin n → Vec F r)

private theorem first_univ :
    (univ : Finset (Fin n × Bool)).image Prod.fst = univ :=
  eq_univ_of_forall fun i => mem_image.mpr ⟨(i,false),mem_univ _,rfl⟩

theorem project_rank (S : Finset (Fin n × Bool)) :
    rk (doubled F v) (S : Set _) = rk (core F v) (S.image Prod.fst : Finset _) := by
  simp only [rk,doubled,eRk_comap,coe_image]

theorem double_rank : (doubled F v).eRank.toNat = (core F v).eRank.toNat := by
  simpa only [eRank_def,doubled_ground,core_ground,coe_univ,first_univ,rk]
    using project_rank F v univ

theorem double_admissible (hv : ∀ i, v i ≠ 0) : IsAdmissible (doubled F v) := by
  refine ⟨fun e hloop => hloop.dep.not_indep ?_,fun e hc => ?_⟩
  · change (core F v).Indep (Prod.fst '' {e}) ∧ Set.InjOn Prod.fst {e}
    rw [Set.image_singleton]
    exact ⟨(linearIndepOn_singleton_iff F).mpr (hv _),Set.injOn_singleton _ _⟩
  · have he := (Bridge.isColoop_iff (doubled F v) (show e ∈ (doubled F v).E from Set.mem_univ _)).mp hc
    have hground : (toRk (doubled F v)).E = univ :=
      Set.Finite.toFinset_eq_univ.mpr (doubled_ground F v)
    have hcov : ((univ : Finset (Fin n × Bool)).erase e).image Prod.fst = univ := by
      apply eq_univ_of_forall; intro i
      refine mem_image.mpr ⟨(i,!e.2),mem_erase.mpr ⟨?_,mem_univ _⟩,rfl⟩
      intro h
      have hh : (!e.2) = e.2 := congrArg Prod.snd h
      cases e.2 <;> simp_all
    rw [hground,toRk_r,toRk_r,project_rank,project_rank,hcov,first_univ] at he
    exact (lt_irrefl _ he)

theorem double_polynomial (x y : ℝ) :
    tutte (doubled F v) x y =
    ∑ A ∈ (univ : Finset (Fin n)).powerset,
      (x-1)^((core F v).eRank.toNat - rk (core F v) (A : Set _)) *
      (y-1)^(A.card - rk (core F v) (A : Set _)) * (2+(y-1))^A.card := by
  classical
  let g := fun A : Finset (Fin n) =>
    (x-1)^((core F v).eRank.toNat-rk (core F v) (A : Set _)) *
    (y-1)^(A.card-rk (core F v) (A : Set _))
  have hground : (doubled F v).ground_finite.toFinset = univ :=
    Set.Finite.toFinset_eq_univ.mpr (doubled_ground F v)
  rw [tutte,hground,double_rank]
  calc
    _ = ∑ S ∈ (univ : Finset (Fin n × Bool)).powerset,
        g (S.image Prod.fst)*(y-1)^(S.card-(S.image Prod.fst).card) := by
      apply sum_congr rfl
      intro S _
      have hrk := Bridge.rk_le_card (core F v) (S.image Prod.fst)
      have hproj : (S.image Prod.fst).card ≤ S.card := card_image_le
      dsimp [g]
      rw [project_rank, mul_assoc,←pow_add]
      congr 2
      omega
    _ = _ := by simpa only [univ_product_univ,g] using sum_fibres (univ : Finset (Fin n)) (y-1) g

theorem collapse_axis (x : ℝ) : tutte (doubled F v) x 0 = tutte (core F v) x 0 := by
  have hground : (core F v).ground_finite.toFinset = univ :=
    Set.Finite.toFinset_eq_univ.mpr (core_ground F v)
  rw [double_polynomial,tutte,hground]
  norm_num

theorem mass_lower (hb : (selections F v).Nonempty) :
    ((2^r*(selections F v).card : ℕ) : ℝ) ≤ tutte (doubled F v) 1 1 := by
  classical
  rw [double_polynomial,core_rank F v hb]
  let f := fun A : Finset (Fin n) => (1-1:ℝ)^(r-rk (core F v) (A : Set _)) *
    (1-1:ℝ)^(A.card-rk (core F v) (A : Set _)) * (2+(1-1:ℝ))^A.card
  change _ ≤ ∑ A ∈ (univ : Finset (Fin n)).powerset, f A
  calc
    _ = ∑ A ∈ selections F v, (2:ℝ)^r := by simp [mul_comm]
    _ = ∑ A ∈ selections F v, f A := by
      apply sum_congr rfl
      intro A hA
      obtain ⟨ha,hi⟩ := mem_filter.mp hA
      have hcard := (mem_powersetCard.mp ha).2
      have hind : (core F v).Indep (A : Set _) := hi
      have hrk : rk (core F v) (A : Set _) = r := by
        simp only [rk,hind.eRk_eq_encard,Set.encard_coe_eq_coe_finsetCard,ENat.toNat_coe,hcard]
      simp [f,hcard,hrk]
    _ ≤ _ := by
      apply sum_le_sum_of_subset_of_nonneg
      · intro A _; exact mem_powerset.mpr (subset_univ _)
      · intros; dsimp [f]; norm_num; positivity

theorem combined_axes_bound (hb : (selections F v).Nonempty) (hr : r ≤ n) {x : ℝ} (hx : 1 < x) :
    tutte (doubled F v) x 0 * tutte (doubled F v) 0 x ≤ (x^3/(x-1))^n := by
  let t := x-1
  have ht : 0 < t := sub_pos.mpr hx
  let C := toRk (core F v)
  let D := toRk (doubled F v)
  have hc : C.E = univ := Set.Finite.toFinset_eq_univ.mpr (core_ground F v)
  have hd : D.E = univ := Set.Finite.toFinset_eq_univ.mpr (doubled_ground F v)
  have hCr : C.r C.E = r := (Bridge.toRk_r_E _).trans (core_rank F v hb)
  have hDr : D.r D.E = r := (Bridge.toRk_r_E _).trans ((double_rank F v).trans (core_rank F v hb))
  have hCc : C.E.card = n := by simp [hc]
  have hDc : D.E.card = 2*n := by simp [hd,Nat.mul_comm]
  have hR : D.dual.r D.dual.E = 2*n-r := by
    rw [RkMat.dual_E,RkMat.dual_r,sdiff_self]
    change D.E.card + D.r ∅ - D.r D.E = _
    rw [D.r_empty,Nat.add_zero,hDc,hDr]
  have hA : tutte (doubled F v) x 0 = C.Z t (-1) unitWeights := by
    rw [collapse_axis,tutte_eq_Z,zero_sub]
  have hB : tutte (doubled F v) 0 x = D.dual.Z t (-1) unitWeights := by
    rw [tutte_eq_Z,RkMat.Z_dual,zero_sub]
  have h1 := rank_axis_bound ht C
  have h2 := rank_axis_bound ht D.dual
  rw [hCr,hCc] at h1
  rw [hR,RkMat.dual_E,hDc] at h2
  rw [hA,hB]
  have hpos := D.dual.Z_nonneg_alpha t unitWeights ht.le (fun _ _ => ⟨zero_le_one,le_rfl⟩)
  calc
    _ ≤ (t^r*(t⁻¹+1)^n)*(t^(2*n-r)*(t⁻¹+1)^(2*n)) :=
      mul_le_mul h1 h2 hpos (by positivity)
    _ = t^(r+(2*n-r))*(t⁻¹+1)^(n+2*n) := by rw [pow_add,pow_add]; ring
    _ = _ := by
      rw [show r+(2*n-r)=2*n by omega,show n+2*n=3*n by omega,pow_mul,pow_mul,←mul_pow]
      congr 1
      have he : x = t+1 := by dsimp [t]; ring
      change t^2*(t⁻¹+1)^3 = x^3/t
      rw [he]
      field_simp [ht.ne']
      ring
end
end FieldThreshold

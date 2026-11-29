import SharedMainTerm
import PrimeGapsTheory.Sieve.S1.Expansion

open Finset Classical
namespace EgyptianWindow.AffineCRT

theorem joint_moduli {k : ℕ} (F : Finset ℕ) (s : Fin k ≃ ↥F) (W : ℕ)
    (D : ℕ → ℕ) (u : Fin k → ℕ) (align : ∀ i, D (s i) = u i)
    (cop : ∀ i, W.Coprime (u i)) :
    DisjointModuli F D ↔ PrimeGaps.PairwiseCoprimeModuli W u := by
  constructor
  · intro dis a b
    refine Fin.cases ?_ (fun i => ?_) a <;> refine Fin.cases ?_ (fun j => ?_) b
    · exact fun n => (n rfl).elim
    · intro _; simpa [Function.onFun] using cop j
    · intro _; simpa [Function.onFun] using (cop i).symm
    · intro ne
      have neq : (s i).val ≠ (s j).val := fun h => ne (congrArg Fin.succ (s.injective (Subtype.ext h)))
      simpa [Function.onFun,←align] using dis _ (s i).property _ (s j).property neq
  · intro dis a ha b hb ne
    let i := s.symm ⟨a,ha⟩
    let j := s.symm ⟨b,hb⟩
    have ai : (s i).val=a := congrArg Subtype.val (s.apply_symm_apply ⟨a,ha⟩)
    have bj : (s j).val=b := congrArg Subtype.val (s.apply_symm_apply ⟨b,hb⟩)
    have nij : i≠j := fun eqn => ne (ai.symm.trans ((congrArg (fun x => (s x).val) eqn).trans bj))
    have c := @dis i.succ j.succ (fun eqn => nij (Fin.succ_injective _ eqn))
    rw [←ai,←bj,align,align]
    simpa [Function.onFun] using c

/-- The signed first-moment main term is precisely the published primed
sum for ordinary translates, for all permissible finitely supported weights. -/
theorem quadratic_first_shared {k : ℕ} (F : Finset ℕ) (s : Fin k ≃ ↥F) (W N : ℕ)
    (l : (Fin k → ℕ) →₀ ℝ) (d : (Fin k → ℕ) → ℕ → ℕ)
    (align : ∀ v ∈ l.support, ∀ i, d v (s i)=v i)
    (supp : ∀ v ∈ l.support, ∀ i, 0<v i ∧ W.Coprime (v i)) :
    quadratic l.support d l (firstMain F W 0 N) = ((N:ℝ)/W) * GPYSieveS1.primedSum W l := by
  classical
  unfold GPYSieveS1.primedSum
  rw [tsum_eq_sum (s := l.support ×ˢ l.support) ?_,mul_sum]
  · unfold quadratic
    rw [← sum_product']
    apply sum_congr rfl
    rintro ⟨v,e⟩ hp
    obtain ⟨hv,he⟩ := mem_product.mp hp
    let u := fun i => Nat.lcm (v i) (e i)
    let D := blocks (d v) (d e)
    have al (i) : D (s i)=u i := by simp only [D,u,blocks,align v hv,align e he]
    have cop (i) : W.Coprime (u i) :=
      (((supp v hv i).2).mul_right (supp e he i).2).of_dvd_right
        (Nat.lcm_dvd (dvd_mul_right ..) (dvd_mul_left ..))
    have joint := joint_moduli F s W D u al cop
    have md : Modulus F W D = W*∏ i, u i := by
      rw [Modulus,← F.prod_coe_sort,← Equiv.prod_comp s]
      simp only [al]
    have pv : ∀ i, 1≤v i := fun i => (supp v hv i).1
    have pe : ∀ i, 1≤e i := fun i => (supp e he i).1
    change _*_*firstMain F W 0 N D = _ * (if (∀ i, 1≤ v i) ∧ (∀ i, 1≤e i) ∧
      PrimeGaps.PairwiseCoprimeModuli W u then _ else 0)
    simp only [firstMain,Nat.cast_zero,sub_zero,md,joint,pv,pe,implies_true,true_and,Nat.cast_mul,Nat.cast_prod]
    split <;> ring
  · rintro ⟨v,e⟩ hp
    have ne : v∉l.support ∨ e∉l.support := by simpa using not_and_or.mp (mt mem_product.mpr hp)
    split
    · rcases ne with hv | he
      · simp [Finsupp.notMem_support_iff.mp hv]
      · simp [Finsupp.notMem_support_iff.mp he]
    · rfl

#print axioms quadratic_first_shared
end EgyptianWindow.AffineCRT

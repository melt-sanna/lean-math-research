import DyadicPrimeMoment
import PrimeGapsTheory.Sieve.S2m.MainCRT

open Finset Classical
namespace EgyptianWindow.AffineCRT

/-- A presieve on the fixed comparison shifts eliminates the
shift-difference condition from the prime-gap library's main term. -/
def CoversGaps {k : ℕ} (h : Fin k → ℕ) (W : ℕ) : Prop :=
  ∀ i j, i≠j → ∀ p : ℕ, p.Prime → p ∣ ((h i : ℤ)-h j).natAbs → p∣W

theorem prime_kernel_shared {k : ℕ} (F : Finset ℕ) (s : Fin k ≃ ↥F)
    (m : Fin k) (W : ℕ) (h : Fin k → ℕ) (gap : CoversGaps h W)
    (l : (Fin k → ℕ) → ℝ) (v e : Fin k → ℕ) (D : ℕ → ℕ) (mass : ℝ)
    (align : ∀ i, D (s i) = (v i).lcm (e i))
    (cop : ∀ i, W.Coprime ((v i).lcm (e i))) :
    l v*l e*primeMain F W (s m) mass D =
      (mass/W.totient) * PrimeGaps.restrictedSummand h m W l (v,e) := by
  have off (i : Fin k) (hi : i≠m) :
      ((h m : ℤ)-h i).gcd (((v i).lcm (e i) : ℕ) : ℤ) = 1 := by
    change ((h m : ℤ)-h i).natAbs.Coprime ((v i).lcm (e i))
    apply Nat.coprime_of_dvd
    intro p hp hpd hpl
    exact hp.ne_one (Nat.eq_one_of_dvd_coprimes (cop i) (gap m i hi.symm p hp hpd) hpl)
  have pair : DisjointModuli F D ↔
      ∀ i j : Fin k, i ≠ j → ((v i).lcm (e i)).Coprime ((v j).lcm (e j)) := by
    constructor
    · intro dis i j ne
      rw [←align,←align]
      exact dis _ (s i).property _ (s j).property (fun eqn => ne (s.injective (Subtype.ext eqn)))
    · intro dis a ha b hb ne
      let i := s.symm ⟨a,ha⟩
      let j := s.symm ⟨b,hb⟩
      have ai : (s i).val=a := congrArg Subtype.val (s.apply_symm_apply ⟨a,ha⟩)
      have bj : (s j).val=b := congrArg Subtype.val (s.apply_symm_apply ⟨b,hb⟩)
      rw [←ai,←bj,align,align]
      exact dis i j (fun eqn => ne (ai.symm.trans ((congrArg (fun x => (s x).val) eqn).trans bj)))
  have at_m : D (s m)=1 ↔ v m=1 ∧ e m=1 := by
    rw [align,Nat.lcm_eq_one_iff]
  have mod_eq : Modulus F W D = W*∏ i, (v i).lcm (e i) := by
    rw [Modulus,← F.prod_coe_sort,← Equiv.prod_comp s]
    simp only [align]
  unfold primeMain PrimeGaps.restrictedSummand
  dsimp only
  by_cases active : DisjointModuli F D ∧ D (s m)=1
  · obtain ⟨hv,he⟩ := at_m.mp active.2
    have dis := pair.mp active.1
    simp only [if_pos active,if_pos (And.intro hv (And.intro he (And.intro cop (And.intro dis off))))]
    rw [mod_eq,PrimeGaps.totient_W_mul_lcm_prod W v e cop dis,Nat.cast_mul,Nat.cast_prod]
    ring
  · rw [if_neg active,if_neg]
    · ring
    · rintro ⟨hv,he,_,dis,_⟩
      exact active ⟨pair.mpr dis,at_m.mpr ⟨hv,he⟩⟩

/-- The identity holds for the whole signed quadratic form before taking
limits, and the right hand sum is over exactly the support of the weights. -/
theorem quadratic_prime_shared {k : ℕ} (F : Finset ℕ) (s : Fin k ≃ ↥F)
    (m : Fin k) (W : ℕ) (h : Fin k → ℕ) (gap : CoversGaps h W)
    (l : (Fin k → ℕ) →₀ ℝ) (d : (Fin k → ℕ) → ℕ → ℕ) (mass : ℝ)
    (align : ∀ v ∈ l.support, ∀ i, d v (s i)=v i)
    (cop : ∀ v ∈ l.support, ∀ i, W.Coprime (v i)) :
    quadratic l.support d l (primeMain F W (s m) mass) =
      (mass/W.totient) * ∑' p, PrimeGaps.restrictedSummand h m W l p := by
  classical
  rw [tsum_eq_sum (s := l.support ×ˢ l.support) ?_,mul_sum]
  · unfold quadratic
    rw [← sum_product']
    apply sum_congr rfl
    rintro ⟨v,e⟩ hp
    obtain ⟨hv,he⟩ := mem_product.mp hp
    apply prime_kernel_shared F s m W h gap
    · intro i; simp only [blocks,align v hv,align e he]
    · intro i
      exact ((cop v hv i).mul_right (cop e he i)).of_dvd_right
        (Nat.lcm_dvd (dvd_mul_right ..) (dvd_mul_left ..))
  · rintro ⟨v,e⟩ hp
    have ne : v ∉ l.support ∨ e ∉ l.support := by simpa using not_and_or.mp (mt mem_product.mpr hp)
    unfold PrimeGaps.restrictedSummand
    dsimp only
    split
    · rcases ne with hv | he
      · simp [Finsupp.notMem_support_iff.mp hv]
      · simp [Finsupp.notMem_support_iff.mp he]
    · rfl

#print axioms quadratic_prime_shared
end EgyptianWindow.AffineCRT

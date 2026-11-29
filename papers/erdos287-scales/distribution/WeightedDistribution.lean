import PublishedDistribution
import PrimeGapsTheory.Sieve.S2m.Error.Main

open Finset Classical ArithmeticFunction zeta
open scoped ArithmeticFunction.zeta
namespace EgyptianWindow.AffineCRT

theorem nat_window (X q : ℕ) :
    MaynardS2Error.windowError X q = intervalError X (2*X) q := by
  unfold MaynardS2Error.windowError
  rw [← Nat.cast_ofNat (R := ℝ) (n := 2), ← Nat.cast_mul, Nat.floor_natCast, Nat.floor_natCast]
  rfl

/-- Summed error of the actual affine quadratic form, for arbitrary signed
coefficients supported on positive tuples. The primes dividing the slope
are removed before constructing the weights. -/
theorem affine_weighted_error {k : ℕ} (hk : 0<k) (θ A : ℝ)
    (h0 : 0<θ) (hθ : θ<1/2) (hA : 1≤A) :
    ∃ C X₀ : ℝ, 0<C ∧ ∀ (F : Finset ℕ) (s : Fin k ≃ ↥F) (m W N : ℕ)
      (L : Finset (Fin k → ℕ)) (d : (Fin k → ℕ) → ℕ → ℕ) (w : (Fin k → ℕ) → ℝ)
      (B : ℝ), X₀ ≤ (m*N : ℕ) → 0<m*W →
      (∀ v ∈ L, ∀ i, d v (s i) = v i) →
      (∀ v ∈ L, (∀ i, 0<v i) ∧ (∏ i, v i).Coprime (m*W)) →
      (∀ v ∈ L, |w v|≤B) →
      (∀ v ∈ L, ∀ e ∈ L, PrimeGaps.qMod (m*W) v e ≤ ⌊((m*N:ℕ):ℝ)^θ⌋₊) →
      quadratic L d (fun v => |w v|) (dyadicErr F W m N) ≤
        B^2 * (C * (m*N : ℕ) / Real.log (m*N : ℕ)^A) := by
  classical
  have lod := BombieriVinogradov.hasLevelOfDistribution
    BombieriVinogradov.bombieriVinogradov hθ
  obtain ⟨C,X₀,hC,hbound⟩ := MaynardS2Error.weighted_modulus_sum_bound (k := k)
    θ h0 (by linarith) lod A hA
  refine ⟨C,X₀,hC,?_⟩
  intro F s m W N L d w B hX hW align supp bound cutoff
  let X : ℕ := m*N
  let Q (p : (Fin k → ℕ) × (Fin k → ℕ)) := PrimeGaps.qMod (m*W) p.1 p.2
  let E (q : ℕ) := MaynardS2Error.windowError X q
  let bins := {q ∈ range (⌊(X:ℝ)^θ⌋₊+1) | 1≤q}
  have eqQ (v) (hv : v∈L) (e) (he : e∈L) :
      m*Modulus F W (blocks (d v) (d e)) = Q (v,e) := by
    unfold Q PrimeGaps.qMod Modulus blocks
    rw [← mul_assoc, ← F.prod_coe_sort, ← Equiv.prod_comp s]
    simp only [align v hv,align e he]
  have maps (p) (hp : p∈L ×ˢ L) : Q p ∈ bins := by
    obtain ⟨hv,he⟩ := mem_product.mp hp
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (cutoff _ hv _ he)),
      Nat.mul_pos hW (prod_pos fun i _ => Nat.lcm_pos ((supp _ hv).1 i) ((supp _ he).1 i))⟩
  have upper (p) (hp : p∈L ×ˢ L) :
      |w p.1| * |w p.2| * dyadicErr F W m N (blocks (d p.1) (d p.2)) ≤ B^2 * E (Q p) := by
    obtain ⟨hv,he⟩ := mem_product.mp hp
    have nn := MaynardS2Error.windowError_nonneg X (Q p)
    have coeff : |w p.1| * |w p.2| ≤ B^2 := by
      rw [pow_two]; exact mul_le_mul (bound _ hv) (bound _ he) (abs_nonneg _) ((abs_nonneg _).trans (bound _ hv))
    unfold dyadicErr
    split
    · rw [eqQ _ hv _ he, ← nat_window]
      exact mul_le_mul_of_nonneg_right coeff nn
    · rw [mul_zero]; exact mul_nonneg (sq_nonneg _) nn
  calc
    _ ≤ ∑ p ∈ L ×ˢ L, B^2 * E (Q p) := by
      unfold quadratic
      rw [← sum_product']
      exact sum_le_sum upper
    _ = B^2 * (∑ q ∈ bins, (#{p ∈ L ×ˢ L | Q p=q} : ℝ) * E q) := by
      rw [← mul_sum, ← sum_fiberwise_of_maps_to maps (g := Q)]
      congr 1
      apply sum_congr rfl
      intro q _
      rw [← nsmul_eq_mul, ← sum_const]
      exact sum_congr rfl fun p hp => congrArg E (mem_filter.mp hp).2
    _ ≤ B^2 * (∑ q ∈ bins, (τ (3*k) q : ℝ)^2 * E q) := by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg B)
      apply sum_le_sum
      intro q _
      apply mul_le_mul_of_nonneg_right _ (MaynardS2Error.windowError_nonneg X q)
      exact_mod_cast (MaynardS2Error.fiber_card_le_tau hk (m*W) hW L supp q).trans
        (Nat.le_self_pow (by norm_num : 2≠0) _)
    _ ≤ _ := mul_le_mul_of_nonneg_left (hbound X hX) (sq_nonneg B)

#print axioms affine_weighted_error
end EgyptianWindow.AffineCRT

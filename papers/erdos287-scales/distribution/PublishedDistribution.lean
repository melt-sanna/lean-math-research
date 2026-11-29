import DyadicCertificate
import PrimeGapsTheory.NumberTheory.PrimeCountingInterval
import Solution

open Finset Classical
namespace EgyptianWindow.AffineCRT

/-- Identity of the actual prime-gap library error and the error in the
finite affine sieve, with both endpoints, modulus and residue convention. -/
theorem published_window_error (N q : ℕ) :
    intervalError N (2*N) q = Nat.primeCountingIocError N (2*N) q := rfl

/-- BV in exactly the discrepancy notation used by the new affine counting
lemmas. The input is the proved declaration exported by the BV project. -/
theorem published_bv (θ A : ℝ) (hθ : θ<1/2) (hA : 1≤A) :
    ∃ C : ℝ, 0<C ∧ ∀ x : ℝ, 3≤x →
      ∑ q ∈ Icc 1 ⌊x^θ⌋₊, bvError x q ≤ C*x/(Real.log x)^A := by
  exact BombieriVinogradov.bombieriVinogradov θ hθ A hA

/-- The actual BV bound after dilating the moduli by a fixed slope. -/
theorem scaled_distribution (m : ℕ) (hm : 0<m) (θ A : ℝ) (hθ : θ<1/2) (hA : 1≤A) :
    ∃ C : ℝ, 0<C ∧ ∀ x R : ℕ, 3≤x → m*R≤⌊(x:ℝ)^θ⌋₊ →
      ∑ q ∈ Icc 1 R, maxError x (m*q) ≤ C*x/(Real.log x)^A := by
  obtain ⟨C,hC,h⟩ := published_bv θ A hθ hA
  exact ⟨C,hC,fun x R hX hR => (sum_scaled_le m x R _ hm hR).trans
    (h x (by exact_mod_cast hX))⟩

#print axioms published_window_error
#print axioms scaled_distribution
end EgyptianWindow.AffineCRT

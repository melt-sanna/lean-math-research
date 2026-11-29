import AlonAsymptotic

open Filter
open scoped Pointwise

/-- The prime-modulus case in the quantifier order of Alon's problem. -/
theorem prime_non_sumset :
    ∃ N : ℕ, ∀ p ≥ N, Nat.Prime p →
      ∃ T : Finset (ZMod p),
        (T.card:ℝ) ≤ 37056*(p:ℝ)^(3/5:ℝ)*(Real.log (p:ℝ))^(4/5:ℝ) ∧
        ∀ A : Set (ZMod p), A+A ≠ (T : Set (ZMod p))ᶜ := by
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.mp AlonAsymptotic.logarithmic_refinement
  exact ⟨N,fun p hp _ => hN p hp⟩

#print axioms AlonAsymptotic.logarithmic_refinement
#print axioms prime_non_sumset

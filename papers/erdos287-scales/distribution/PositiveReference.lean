import Solution
import PrimeGapsTheory.Variational.MkApprox
import PrimeGapsTheory.Endgame.MainProp

open Filter Finset Real MeasureTheory
open scoped PrimeGaps Topology
namespace EgyptianWindow.Reference

/-- One fixed smooth weight in 105 variables gives a positive proportional
surplus in every sufficiently large ordinary-translate window. The same
function, truncation exponent and surplus constant work for all fixed
admissible comparison tuples. -/
theorem positive_reference :
    ∃ θ δ c : ℝ, 0<θ ∧ θ<1/2 ∧ 0<δ ∧ δ<θ/2 ∧ 0<c ∧
    ∃ G : EuclideanSpace ℝ (Fin 105) → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) G ∧ Function.support G ⊆ 𝓡 105 ∧
      ∀ (h : Fin 105 → ℕ), GPYSieveS1.IsAdmissible h → ∀ᶠ N : ℕ in atTop,
        let W := PrimeGaps.sieveModulus N
        let R := (N:ℝ)^(θ/2-δ)
        let l := PrimeGaps.l₀ R W (fun x => G (WithLp.toLp 2 x.ofLp))
        ∀ a : ZMod W, (∀ i, ((a.val : ℤ)+h i).gcd W=1) →
          c * PrimeGaps.mainScale 105 N R W ≤ PrimeGaps.S₂ h l N a - PrimeGaps.S₁ h l N a := by
  let M := PrimeGaps.M 105
  have four : (4:ℝ)<M := PrimeGaps.four_lt_M_verified
  have mp : 0<M := by linarith
  let θ := 1/4+1/M
  have tpos : 0<θ := by dsimp [θ]; positivity
  have thalf : θ<1/2 := by
    have := one_div_lt_one_div_of_lt (by norm_num : (0:ℝ)<4) four
    dsimp [θ]; linarith
  have above : 1<θ*M/2 := by
    have eqn : θ*M/2=M/8+1/2 := by dsimp [θ]; field_simp; ring
    rw [eqn]; linarith
  obtain ⟨G,hG,hGsupport,gmem,gpos,δ,hd,wit⟩ := PrimeGaps.maynard_smooth_witness_ineq
    105 (by decide) θ ⟨tpos,by linarith⟩ (θ*M/2-1) (sub_pos.mpr above) 1 (by dsimp [M]; ring)
  have supp := (subset_tsupport G).trans hGsupport
  let f := gmem.toLp G
  let J := ∑ i, PrimeGaps.J i f
  have jnn : 0≤J := sum_nonneg fun i _ => by rw [PrimeGaps.J_eq_normSq]; positivity
  have hdθ : δ<θ/2 := by
    change 1*‖f‖^2 < (θ/2-δ)*J at wit
    by_contra! bad
    have := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr bad) jnn
    linarith 
  let b := (θ/2-δ)*J-‖f‖^2
  have bp : 0<b := by dsimp [b,J,f]; linarith only [wit]
  refine ⟨θ,δ,b/2,tpos,thalf,hd,hdθ,by positivity,G,hG,supp,?_⟩
  intro h hadm
  have lod := BombieriVinogradov.hasLevelOfDistribution BombieriVinogradov.bombieriVinogradov thalf
  obtain ⟨e,ez,Z,bound⟩ := PrimeGaps.MainProp.lem_S_asymptotic (by decide) h hadm G hG supp
    θ δ tpos thalf hd hdθ 1 one_pos lod
  filter_upwards [ez.eventually_lt_const (show 0<b/2 by positivity),
    (eventually_ge_atTop Z).natCast_atTop,eventually_ge_atTop 2] with N he hz hn
  dsimp only
  intro a ha
  have boundN := (abs_le.mp (bound N hz a ha)).1
  simp only [one_mul] at boundN
  let R := (N:ℝ)^(θ/2-δ)
  let W := PrimeGaps.sieveModulus N
  have np : 1<(N:ℝ) := by exact_mod_cast (by omega : 1<N)
  have lp : 0<log R := log_pos (one_lt_rpow np (sub_pos.mpr hdθ))
  have wp : 0<(W:ℝ) := by exact_mod_cast PrimeGaps.W_pos
  have phi : 0<(W.totient:ℝ) := PrimeGaps.totient_W_pos
  have sc : 0≤PrimeGaps.mainScale 105 N R W := by unfold PrimeGaps.mainScale; positivity
  change -(e N*PrimeGaps.mainScale 105 N R W) ≤ _-PrimeGaps.mainScale 105 N R W*b at boundN
  linarith only [boundN,mul_le_mul_of_nonneg_right he.le sc]

#print axioms positive_reference
end EgyptianWindow.Reference

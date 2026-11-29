import SupportedError
import PrimeGapsTheory.Sieve.Transforms.YmSubstituteSmooth
import PrimeGapsTheory.Sieve.S2m.Smooth

open Finset Classical Filter Real
open scoped PrimeGaps Topology
namespace EgyptianWindow.AffineCRT

/-- Power savings in the logarithm for the quadratic error of the actual
smooth Maynard coefficients, at every fixed slope. -/
theorem smooth_error_power {k : ℕ} (hk : 2≤k) (m : ℕ) (hm : 0<m)
    (θ δ : ℝ) (tpos : 0<θ) (half : θ<1/2) (dpos : 0<δ) (trunc : δ<θ/2)
    (G : EuclideanSpace ℝ (Fin k) → ℝ) (hG : ContDiff ℝ (⊤ : ℕ∞) G)
    (hs : Function.support G ⊆ 𝓡 k) (H : ℕ) (hH : 0<H) :
    ∃ C : ℝ, 0≤C ∧ ∀ᶠ N : ℕ in atTop,
      let W := PrimeGaps.sieveModulus N
      let l := PrimeGaps.l₀ ((N:ℝ)^(θ/2-δ)) W (fun x => G (WithLp.toLp 2 x.ofLp))
      ∀ (F : Finset ℕ) (s : Fin k ≃ ↥F) (d : (Fin k → ℕ) → ℕ → ℕ),
        (∀ v ∈ l.support, ∀ i, d v (s i)=v i) →
        quadratic l.support d (fun v => |l v|) (dyadicErr F W m N) ≤
          C * N/(log N)^H := by
  let η := (θ+1/2)/2
  have hη : θ<η := by dsimp [η]; linarith
  have ηh : η<1/2 := by dsimp [η]; linarith
  let A := H+2*k
  have hA : (1:ℝ)≤(A:ℝ) := by exact_mod_cast (by dsimp [A]; omega : 1≤A)
  obtain ⟨C,hC,herr⟩ := supported_affine_error (by omega : 0<k) m hm θ δ η A dpos hη
    (tpos.trans hη) ηh hA
  obtain ⟨K,Z,kp,hw⟩ := MaynardS2Error.lambdaMax_bound k hk θ δ dpos trunc (by linarith)
  let B := K * MaynardSmoothY.Fmax G
  have bn : 0≤B := mul_nonneg kp.le (MaynardSmoothY.Fmax_nonneg G hG)
  refine ⟨B^2*C*m,by positivity,?_⟩
  filter_upwards [herr,(eventually_ge_atTop Z).natCast_atTop,eventually_ge_atTop 2] with N hN hz n
  dsimp only
  intro F s d align
  let R := (N:ℝ)^(θ/2-δ)
  let W := PrimeGaps.sieveModulus N
  let l := PrimeGaps.l₀ R W (fun x => G (WithLp.toLp 2 x.ofLp))
  let sieveWeights : MaynardS2Error.SieveWeights k N θ δ := ⟨l,PrimeGaps.hasPermissibleSupport_l₀⟩
  have np : (0:ℝ)<N := by exact_mod_cast (by omega : 0<N)
  have lp : 0<log (N:ℝ) := log_pos (by exact_mod_cast (by omega : 1<N))
  have ymax := MaynardSmoothY.maxRealAbs_lambda0_le_Fmax R W G hk
    (rpow_pos_of_pos np _) hG hs
  have weights (v) (_ : v∈l.support) : |l v| ≤ B*(log N)^k := by
    apply (hw N hz sieveWeights v).trans
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ymax kp.le) (pow_nonneg lp.le _)
  have E := hN F s sieveWeights d (B*(log N)^k) align weights
  rw [rpow_natCast] at E
  apply E.trans
  have leN : N≤m*N := by simpa using Nat.mul_le_mul_right N hm
  have logs := log_le_log np (show (N:ℝ)≤(m*N:ℕ) by exact_mod_cast leN)
  calc _ ≤ (B*(log N)^k)^2 * (C*(m*N:ℕ)/(log N)^A) := by
           apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
           exact div_le_div_of_nonneg_left (by positivity) (pow_pos lp _) (pow_le_pow_left₀ lp.le logs A)
    _ = _ := by
      rw [Nat.cast_mul,show A=H+k*2 by dsimp [A]; omega,pow_add,pow_mul]
      field_simp

/-- The main term dominates N / log(N)^(2k+3) at large N. -/
theorem mainScale_lower (k : ℕ) (α : ℝ) (ha : 0<α) :
    ∀ᶠ N : ℕ in atTop, (N:ℝ)/(log N)^(2*k+3) ≤
      PrimeGaps.mainScale k N ((N:ℝ)^α) (PrimeGaps.sieveModulus N) := by
  have logs : Tendsto (fun N : ℕ => log (N:ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [PrimeGaps.S2mSmooth.W_pow_D0_le k,
    (PrimeGaps.D0_tendsto_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop (1:ℝ),
    logs.eventually_ge_atTop (1/α), eventually_ge_atTop 2] with N growth D big n
  let W := PrimeGaps.sieveModulus N
  have np : (0:ℝ)<N := by exact_mod_cast (by omega : 0<N)
  have lp : 0<log (N:ℝ) := log_pos (by exact_mod_cast (by omega : 1<N))
  have wp : (0:ℝ)<W := by exact_mod_cast PrimeGaps.W_pos
  have lr : 1 ≤ log ((N:ℝ)^α) := by rw [log_rpow np]; linarith only [(div_le_iff₀ ha).mp big]
  have Wbound : (W:ℝ)^(k+1) ≤ (log N)^(2*k+3) :=
    (le_mul_of_one_le_right (pow_nonneg wp.le _) D).trans growth
  unfold PrimeGaps.mainScale
  apply (div_le_div_of_nonneg_left np.le (pow_pos wp _) Wbound).trans
  exact div_le_div_of_nonneg_right
    ((le_mul_of_one_le_left np.le (one_le_pow₀ PrimeGaps.one_le_totient_W)).trans
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ lr))) (pow_nonneg wp.le _)

#print axioms smooth_error_power
#print axioms mainScale_lower

/-- The affine prime error costs arbitrarily small fractions of the same
main scale used by the positive reference witness. -/
theorem smooth_error_negligible {k : ℕ} (hk : 2≤k) (m : ℕ) (hm : 0<m)
    (θ δ : ℝ) (tpos : 0<θ) (half : θ<1/2) (dpos : 0<δ) (trunc : δ<θ/2)
    (G : EuclideanSpace ℝ (Fin k) → ℝ) (hG : ContDiff ℝ (⊤ : ℕ∞) G)
    (hs : Function.support G ⊆ 𝓡 k) (ε : ℝ) (hε : 0<ε) :
    ∀ᶠ N : ℕ in atTop,
      let W := PrimeGaps.sieveModulus N
      let R := (N:ℝ)^(θ/2-δ)
      let l := PrimeGaps.l₀ R W (fun x => G (WithLp.toLp 2 x.ofLp))
      ∀ (F : Finset ℕ) (s : Fin k ≃ ↥F) (d : (Fin k → ℕ) → ℕ → ℕ),
        (∀ v ∈ l.support, ∀ i, d v (s i)=v i) →
        quadratic l.support d (fun v => |l v|) (dyadicErr F W m N) ≤
          ε * PrimeGaps.mainScale k N R W := by
  let H := 2*k+3
  obtain ⟨C,hC,law⟩ := smooth_error_power hk m hm θ δ tpos half dpos trunc G hG hs
    (H+1) (by omega)
  have grow : Tendsto (fun N : ℕ => log (N:ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [law,mainScale_lower k _ (sub_pos.mpr trunc),
    grow.eventually_ge_atTop (C/ε),eventually_ge_atTop 2] with N bound lower big hn
  dsimp only
  intro F s d al
  have lp : 0<log (N:ℝ) := log_pos (by exact_mod_cast (by omega : 1<N))
  apply (bound F s d al).trans
  calc C*N/(log N)^(H+1) = (C/log N)*((N:ℝ)/(log N)^H) := by rw [pow_succ]; ring
    _ ≤ ε * _ := mul_le_mul_of_nonneg_right ((div_le_iff₀ lp).mpr (by linarith only [(div_le_iff₀ hε).mp big]))
        (div_nonneg (Nat.cast_nonneg _) (pow_nonneg lp.le _))
    _ ≤ _ := mul_le_mul_of_nonneg_left lower hε.le

#print axioms smooth_error_negligible
end EgyptianWindow.AffineCRT

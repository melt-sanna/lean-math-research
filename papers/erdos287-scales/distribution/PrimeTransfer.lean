import SmoothError
import FirstTransfer
import ScaledPrimeMass

open Finset Classical Filter Real MeasureTheory
open scoped PrimeGaps Topology
namespace EgyptianWindow.AffineCRT

private theorem log_cost (k : ℕ) (α C ε : ℝ) (ha : 0<α) (he : 0<ε) :
    ∀ᶠ N : ℕ in atTop, C*N/(log N)^(2*k+4) ≤ ε*scale k α N := by
  have grow : Tendsto (fun N : ℕ => log (N:ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [mainScale_lower k α ha,grow.eventually_ge_atTop (C/ε),eventually_ge_atTop 2]
    with N low big n
  have lp : 0<log (N:ℝ) := log_pos (by exact_mod_cast (by omega : 1<N))
  calc _ = (C/log N)*((N:ℝ)/(log N)^(2*k+3)) := by rw [show 2*k+4=(2*k+3)+1 by omega,pow_succ]; ring
    _ ≤ ε * _ := mul_le_mul_of_nonneg_right ((div_le_iff₀ lp).mpr (by linarith only [(div_le_iff₀ he).mp big]))
      (div_nonneg (Nat.cast_nonneg _) (pow_nonneg lp.le _))
    _ ≤ _ := mul_le_mul_of_nonneg_left low he.le

/-- Uniform upper bound for a single reference prime component, on its
natural scale. This controls the cost of replacing its prime mass by the
mass at a different slope even when the kernel has signed coefficients. -/
theorem reference_component_bound {k : ℕ} (hk : 2≤k) (h : Fin k → ℕ) (hi : Function.Injective h)
    (j : Fin k) (θ δ : ℝ) (tpos : 0<θ) (half : θ<1/2) (dpos : 0<δ) (trunc : δ<θ/2)
    (G : EuclideanSpace ℝ (Fin k) → ℝ) (hG : ContDiff ℝ (⊤ : ℕ∞) G)
    (hs : Function.support G ⊆ 𝓡 k) :
    ∃ K : ℝ, 0<K ∧ ∀ᶠ N : ℕ in atTop, ∀ a : ZMod (PrimeGaps.sieveModulus N),
      (∀ i, ((a.val:ℤ)+h i).gcd (PrimeGaps.sieveModulus N)=1) →
      PrimeGaps.S₂m h (smoothWeights G (θ/2-δ) N) N a j ≤ K*scale k (θ/2-δ) N := by
  let α := θ/2-δ
  let f := (PrimeGaps.MainProp.canonMemLp G hG hs).toLp G
  let Y := MaynardSmoothY.Fmax G
  have lod := BombieriVinogradov.hasLevelOfDistribution BombieriVinogradov.bombieriVinogradov half
  obtain ⟨C,cp,Z,est⟩ := PrimeGaps.lem_S2m_smooth j hk h hi G hG hs θ δ tpos half dpos trunc lod
  refine ⟨|α*PrimeGaps.J j f|+C*Y^2+1,by positivity,?_⟩
  filter_upwards [(eventually_ge_atTop Z).natCast_atTop,eventually_ge_atTop 2,
    (PrimeGaps.D0_tendsto_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop (1:ℝ)]
    with N hz n hd
  intro a valid
  let R := radius α N
  let W := PrimeGaps.sieveModulus N
  let D := PrimeGaps.D₀ (N:ℝ)
  let S := scale k α N
  have np : 1<(N:ℝ) := by exact_mod_cast (by omega : 1<N)
  have lnN := log_pos np
  have logR : log R=α*log N := log_rpow (zero_lt_one.trans np) α
  have lr : 0<log R := log_pos (one_lt_rpow np (sub_pos.mpr trunc))
  have sn : 0≤S := by change 0≤(W.totient:ℝ)^k*N*(log R)^k/(W:ℝ)^(k+1); positivity
  have upper := (abs_le.mp (est N hz a valid)).2
  have mass : (W.totient:ℝ)^k*N*(log R)^(k+1)/((W:ℝ)^(k+1)*log N) = S*α := by
    change _ = ((W.totient:ℝ)^k*N*(log R)^k/(W:ℝ)^(k+1))*α
    rw [pow_succ,logR]; field_simp
  have err : C*Y^2*(W.totient:ℝ)^k*N*(log R)^k/((W:ℝ)^(k+1)*D) = C*Y^2*(S/D) := by
    dsimp [S,scale,PrimeGaps.mainScale,W,R,D,α,radius]; ring
  change _ - ((W.totient:ℝ)^k*N*(log R)^(k+1)/((W:ℝ)^(k+1)*log N))*PrimeGaps.J j f ≤
    C*Y^2*(W.totient:ℝ)^k*N*(log R)^k/((W:ℝ)^(k+1)*D) at upper
  rw [mass,err] at upper
  have divlt : S/D ≤ S := div_le_self sn hd
  have term := mul_le_mul_of_nonneg_left divlt (mul_nonneg cp.le (sq_nonneg Y))
  have main := mul_le_mul_of_nonneg_right (le_abs_self (α*PrimeGaps.J j f)) sn
  linarith only [upper,term,main,sn]

/-- Eventual replacement of one prime component by its affine lower
certificate. No prime distribution or sieve proposition is assumed. -/
theorem prime_transfer {k : ℕ} (hk : 2≤k) (h : Fin k → ℕ) (hi : Function.Injective h)
    (F : Finset ℕ) (s : Fin k ≃ ↥F) (j : Fin k) (mp : 0<(s j).val)
    (θ δ : ℝ) (tpos : 0<θ) (half : θ<1/2) (dpos : 0<δ) (trunc : δ<θ/2)
    (G : EuclideanSpace ℝ (Fin k) → ℝ) (hG : ContDiff ℝ (⊤ : ℕ∞) G)
    (hs : Function.support G ⊆ 𝓡 k) (ε : ℝ) (hε : 0<ε) :
    ∀ᶠ N : ℕ in atTop,
      let W := PrimeGaps.sieveModulus N
      let l := smoothWeights G (θ/2-δ) N
      ∀ a : ZMod W, (∀ i, ((a.val:ℤ)+h i).gcd W=1) → CoversGaps h W →
      ∀ d : (Fin k → ℕ) → ℕ → ℕ, (∀ v ∈ l.support, ∀ i, d v (s i)=v i) →
        PrimeGaps.S₂m h l N a j - ε*scale k (θ/2-δ) N ≤
          lowerPrime F W N (s j) l.support d l := by
  let m := (s j).val
  let α := θ/2-δ
  let Y := MaynardSmoothY.Fmax G
  let H := 2*k+4
  have halfε : 0<ε/4 := by positivity
  have lod := BombieriVinogradov.hasLevelOfDistribution BombieriVinogradov.bombieriVinogradov half
  obtain ⟨K,kp,hK⟩ := reference_component_bound hk h hi j θ δ tpos half dpos trunc G hG hs
  obtain ⟨C,Z,cp,_,bounds⟩ := PrimeGaps.S₂m_CRT_main_term_BV_error hk h j hi θ δ dpos trunc half lod
    H (by exact_mod_cast (by dsimp [H]; omega : 0<H))
  have clos := Metric.tendsto_nhds.mp (prime_mass_ratio m mp) (min (1/2) (ε/(4*K)))
    (lt_min (by norm_num) (div_pos hε (by positivity)))
  filter_upwards [clos,hK,(eventually_ge_atTop Z).natCast_atTop,eventually_ge_atTop 2,
    log_cost k α (C*Y^2) (ε/4) (sub_pos.mpr trunc) halfε,
    smooth_error_negligible hk m mp θ δ tpos half dpos trunc G hG hs (ε/4) halfε]
    with N close ref hz n small affine
  dsimp only
  intro a valid gap d align
  let W := PrimeGaps.sieveModulus N
  let R := radius α N
  let l := smoothWeights G α N
  let S := scale k α N
  let mass := (Nat.primeCountingIoc N (2*N):ℝ)
  let newMass := (Nat.primeCountingIoc (m*N) (2*(m*N)):ℝ)/m
  let r := newMass/mass
  let T := PrimeGaps.S₂m h l N a j
  let kernel := ∑' p, PrimeGaps.restrictedSummand h j W l p
  let old := mass/W.totient*kernel
  have np : 1<(N:ℝ) := by exact_mod_cast (by omega : 1<N)
  have lnN := log_pos np
  have rp : 0<R := rpow_pos_of_pos (zero_lt_one.trans np) _
  have lr := log_pos (one_lt_rpow np (sub_pos.mpr trunc))
  have sn : 0≤S := by change 0≤(W.totient:ℝ)^k*N*(log R)^k/(W:ℝ)^(k+1); positivity
  change |r-1| < min (1/2) (ε/(4*K)) at close
  have x := abs_lt.mp (close.trans_le (min_le_left ..))
  have rn : 0≤r := by linarith only [x.1]
  have rt : r≤2 := by linarith only [x.2]
  have mne : mass≠0 := by intro eqn; norm_num [r,eqn] at x
  have ls : l.HasPermissibleSupport ⌊R⌋₊ W := PrimeGaps.hasPermissibleSupport_l₀
  have ymax : (PrimeGaps.lToY l).maxRealAbs≤Y := MaynardSmoothY.maxRealAbs_lambda0_le_Fmax R W G hk rp hG hs
  have ysq := pow_le_pow_left₀ Finsupp.maxRealAbs_nonneg ymax 2
  have baseline := (abs_le.mp (bounds N hz a valid l ls)).2
  rw [rpow_natCast] at baseline
  change T-old ≤ C*(PrimeGaps.lToY l).maxRealAbs^2*N/(log N)^H at baseline
  have cost : T-old ≤ ε/4*S := by
    apply baseline.trans
    apply le_trans _ small
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left ysq cp.le) (Nat.cast_nonneg _)) (pow_nonneg lnN.le H)
  have oldscaled := mul_le_mul_of_nonneg_left cost rn
  have charged := mul_le_mul_of_nonneg_right rt (mul_nonneg halfε.le sn)
  have gain := abs_lt.mp (close.trans_le (min_le_right ..))
  have rg : 1-r ≤ ε/(4*K) := by linarith only [gain.1]
  have tn : 0≤T := sum_nonneg fun _ _ => mul_nonneg (by positivity) PrimeGaps.w_nonneg
  have rgT := (mul_le_mul_of_nonneg_right rg tn).trans
    (mul_le_mul_of_nonneg_left (ref a valid) (by positivity))
  have fact : ε/(4*K)*(K*S)=ε/4*S := by field_simp
  rw [fact] at rgT
  have main := quadratic_prime_shared F s j W h gap l d newMass align (fun v hv i =>
    ((ls.coprime_prod_W_of_ne_zero (Finsupp.mem_support_iff.mp hv)).of_dvd_left
        (dvd_prod_of_mem v (mem_univ i))).symm)
  have identity : newMass/W.totient*kernel=r*old := by dsimp [r,old]; field_simp
  change _ = newMass/W.totient*kernel at main
  rw [identity] at main
  have err := affine F s d align
  unfold lowerPrime
  change T-ε*S ≤ quadratic l.support d l (primeMain F W (s j) newMass) - _
  rw [main]
  linarith only [oldscaled,charged,rgT,err]

#print axioms prime_transfer
end EgyptianWindow.AffineCRT

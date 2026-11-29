import WeightedDistribution

open Finset Classical Filter Real
namespace EgyptianWindow.AffineCRT

/-- The actual support of Maynard's weights is small enough even after
multiplication of every modulus by an arbitrary fixed slope. -/
theorem supported_modulus {k : ℕ} (m : ℕ) (hm : 0<m) (θ δ η : ℝ)
    (hd : 0<δ) (hgap : θ<η) (hη : 0≤η) :
    ∀ᶠ N : ℕ in atTop, ∀ (w : MaynardS2Error.SieveWeights k N θ δ),
      ∀ v ∈ w.lam.support, ∀ e ∈ w.lam.support,
        PrimeGaps.qMod (m*PrimeGaps.sieveModulus N) v e ≤ ⌊((m*N:ℕ):ℝ)^η⌋₊ := by
  obtain ⟨Z,hWR⟩ := MaynardS2Error.primorial_D0_Rsq_lt_Npow (θ := θ) hd
  have grows : Tendsto (fun N : ℕ => (N:ℝ)^(η-θ)) atTop atTop :=
    (tendsto_rpow_atTop (sub_pos.mpr hgap)).comp tendsto_natCast_atTop_atTop
  filter_upwards [grows.eventually_ge_atTop (m:ℝ),
    (eventually_ge_atTop Z).natCast_atTop, eventually_ge_atTop 1] with N hM hZ hN
  intro w v hv e he
  have np : (0:ℝ)<N := by exact_mod_cast hN
  have prod_le (v) (hv : v∈w.lam.support) :
      ((∏ i, v i : ℕ):ℝ) ≤ (N:ℝ)^(θ/2-δ) := le_trans
    (by exact_mod_cast (mem_permissibleSupport_iff.mp (w.support hv)).1)
    (Nat.floor_le (rpow_nonneg np.le _))
  have vp (v) (hv : v∈w.lam.support) (i) : 0<v i :=
    Nat.pos_of_ne_zero (squarefree_of_mem_permissibleSupport (w.support hv) i).ne_zero
  have lc : ∏ i, Nat.lcm (v i) (e i) ≤ (∏ i, v i)*(∏ i, e i) := by
    rw [← prod_mul_distrib]
    exact prod_le_prod (fun _ _ => Nat.zero_le _) fun i _ => Nat.lcm_le_mul (vp _ hv i) (vp _ he i)
  have lcr : ((∏ i, Nat.lcm (v i) (e i) : ℕ):ℝ) ≤ ((N:ℝ)^(θ/2-δ))^2 := by
    apply le_trans (by exact_mod_cast lc : _ ≤ ((∏ i,v i:ℕ):ℝ)*((∏ i,e i:ℕ):ℝ))
    rw [pow_two]; exact mul_le_mul (prod_le _ hv) (prod_le _ he) (by positivity) (rpow_nonneg np.le _)
  apply Nat.le_floor
  rw [PrimeGaps.qMod,Nat.cast_mul,Nat.cast_mul,mul_assoc]
  calc _ ≤ (m:ℝ)*(N:ℝ)^θ := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact (mul_le_mul_of_nonneg_left lcr (by positivity)).trans (hWR N hZ).le
    _ ≤ (N:ℝ)^(η-θ)*(N:ℝ)^θ := mul_le_mul_of_nonneg_right hM (rpow_nonneg np.le _)
    _ = (N:ℝ)^η := by rw [←rpow_add np]; congr 1; ring
    _ ≤ _ := rpow_le_rpow np.le (by exact_mod_cast (by simpa using Nat.mul_le_mul_right N hm : N≤m*N)) hη

/-- For the permitted weight support at each scale, the affine prime
quadratic error is bounded with no distribution or modulus-cutoff hypothesis. -/
theorem supported_affine_error {k : ℕ} (hk : 0<k) (m : ℕ) (hm : 0<m)
    (θ δ η A : ℝ) (hd : 0<δ) (hgap : θ<η) (hη : 0<η) (hhalf : η<1/2) (hA : 1≤A) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ N : ℕ in atTop,
      ∀ (F : Finset ℕ) (s : Fin k ≃ ↥F)
        (w : MaynardS2Error.SieveWeights k N θ δ) (d : (Fin k → ℕ) → ℕ → ℕ)
        (B : ℝ), (∀ v ∈ w.lam.support, ∀ i, d v (s i)=v i) →
        (∀ v ∈ w.lam.support, |w.lam v|≤B) →
        quadratic w.lam.support d (fun v => |w.lam v|) (dyadicErr F (PrimeGaps.sieveModulus N) m N) ≤
          B^2 * (C * (m*N:ℕ) / log (m*N:ℕ)^A) := by
  obtain ⟨C,X₀,hC,law⟩ := affine_weighted_error hk η A hη hhalf hA
  refine ⟨C,hC,?_⟩
  filter_upwards [supported_modulus (k := k) m hm θ δ η hd hgap hη.le,
    (PrimeGaps.D0_tendsto_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop (m:ℝ),
    (eventually_ge_atTop X₀).natCast_atTop] with N cut hD large
  intro F s w d B align bw
  apply law F s m _ N _ d w.lam B (large.trans (by exact_mod_cast (by simpa using Nat.mul_le_mul_right N hm : N≤m*N)))
    (Nat.mul_pos hm PrimeGaps.W_pos) align _ bw (cut w)
  intro v hv
  have cop := w.support.coprime_prod_W_of_ne_zero (Finsupp.mem_support_iff.mp hv)
  refine ⟨fun i => Nat.pos_of_ne_zero (squarefree_of_mem_permissibleSupport (w.support hv) i).ne_zero,
    Nat.Coprime.mul_right ?_ cop⟩
  apply Nat.coprime_of_dvd
  intro p hp hpv hpm
  have pd : p∣PrimeGaps.sieveModulus N :=
    hp.dvd_W_iff_le_D₀.mpr (le_trans (by exact_mod_cast Nat.le_of_dvd hm hpm) hD)
  exact hp.ne_one (Nat.eq_one_of_dvd_coprimes cop hpv pd)

#print axioms supported_affine_error
end EgyptianWindow.AffineCRT

import SharedFirstMoment
import PrimeGapsTheory.Endgame.MainProp
import PrimeGapsTheory.Sieve.Transforms.YmSubstituteSmooth

open Finset Classical Filter Real
open scoped PrimeGaps Topology
namespace EgyptianWindow.AffineCRT

noncomputable abbrev radius (α : ℝ) (N : ℕ) := (N:ℝ)^α
noncomputable abbrev smoothWeights {k : ℕ} (G : EuclideanSpace ℝ (Fin k) → ℝ) (α : ℝ) (N : ℕ) :=
  PrimeGaps.l₀ (radius α N) (PrimeGaps.sieveModulus N) (fun x => G (WithLp.toLp 2 x.ofLp))
noncomputable abbrev scale (k : ℕ) (α : ℝ) (N : ℕ) :=
  PrimeGaps.mainScale k N (radius α N) (PrimeGaps.sieveModulus N)

theorem first_transfer {k : ℕ} (hk : 2≤k) (h : Fin k → ℕ) (hadm : GPYSieveS1.IsAdmissible h)
    (θ δ : ℝ) (tpos : 0<θ) (half : θ<1/2) (dpos : 0<δ) (trunc : δ<θ/2)
    (G : EuclideanSpace ℝ (Fin k) → ℝ) (hG : ContDiff ℝ (⊤ : ℕ∞) G)
    (hs : Function.support G ⊆ 𝓡 k) (ε : ℝ) (hε : 0<ε) :
    ∀ᶠ N : ℕ in atTop,
      let W := PrimeGaps.sieveModulus N
      let l := smoothWeights G (θ/2-δ) N
      ∀ a : ZMod W, (∀ i, ((a.val:ℤ)+h i).gcd W=1) →
      ∀ (F : Finset ℕ) (s : Fin k ≃ ↥F) (d : (Fin k → ℕ) → ℕ → ℕ),
        (∀ v ∈ l.support, ∀ i, d v (s i)=v i) →
        quadratic l.support d l (firstMain F W 0 N) + (∑ v ∈ l.support, |l v|)^2 ≤
          PrimeGaps.S₁ h l N a + ε*scale k (θ/2-δ) N := by
  have ht : θ∈Set.Ioo (0:ℝ) 1 := ⟨tpos,by linarith⟩
  have hd : δ∈Set.Ioo (0:ℝ) (θ/2) := ⟨dpos,trunc⟩
  obtain ⟨K,kp,Z,hl⟩ := GPYSieveS1.lem_l1_bound hk θ δ ht hd
  obtain ⟨U,up,small⟩ := PrimeGaps.crt_error_negligible k
  obtain ⟨C,cp,T,monic⟩ := GPYSieveS1.main_S1_asymptotic hk h hadm θ δ ht hd
  let Y := MaynardSmoothY.Fmax G
  have yn : 0≤Y := MaynardSmoothY.Fmax_nonneg G hG
  let B := (C+K^2*U)*Y^2
  have grow := PrimeGaps.D0_tendsto_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [small θ δ Y tpos ht.2 dpos trunc yn,(eventually_ge_atTop Z).natCast_atTop,
    (eventually_ge_atTop T).natCast_atTop,grow.eventually_ge_atTop (B/ε),
    grow.eventually_ge_atTop (1:ℝ),eventually_ge_atTop 2] with N truncErr hz hT low hD n
  dsimp only
  intro a valid F s d align
  let W := PrimeGaps.sieveModulus N
  let R := radius (θ/2-δ) N
  let l := smoothWeights G (θ/2-δ) N
  let S := scale k (θ/2-δ) N
  let D := PrimeGaps.D₀ (N:ℝ)
  have np : 1<(N:ℝ) := by exact_mod_cast (by omega : 1<N)
  have rp : 1<R := one_lt_rpow np (sub_pos.mpr trunc)
  have lp := log_pos rp
  have dp : 0<D := zero_lt_one.trans_le hD
  have wp : 0<(W:ℝ) := by exact_mod_cast PrimeGaps.W_pos
  have sn : 0≤S := by
    change 0≤(W.totient:ℝ)^k*N*(log R)^k/(W:ℝ)^(k+1)
    positivity
  have ls : l.HasPermissibleSupport ⌊R⌋₊ W := PrimeGaps.hasPermissibleSupport_l₀
  have ymax : (PrimeGaps.lToY l).maxRealAbs≤Y :=
    MaynardSmoothY.maxRealAbs_lambda0_le_Fmax R W G hk (zero_lt_one.trans rp) hG hs
  have ysq : (PrimeGaps.lToY l).maxRealAbs^2 ≤ Y^2 :=
    pow_le_pow_left₀ Finsupp.maxRealAbs_nonneg ymax _
  have al := quadratic_first_shared F s W N l d align (fun v hv i =>
    ⟨Nat.pos_of_ne_zero (squarefree_of_mem_permissibleSupport (ls hv) i).ne_zero,
      ((ls.coprime_prod_W_of_ne_zero (Finsupp.mem_support_iff.mp hv)).of_dvd_left
        (dvd_prod_of_mem v (mem_univ i))).symm⟩)
  have vp : GPYSieveS1.V0Valid h W a.val :=
    ⟨ZMod.val_lt a, fun i => Int.isCoprime_iff_gcd_eq_one.mpr (valid i)⟩
  have ma := (abs_le.mp (monic N hT l ls a.val vp)).1
  rw [←PrimeGaps.MainProp.S1_eq_gpy] at ma
  have mupper : quadratic l.support d l (firstMain F W 0 N) ≤ PrimeGaps.S₁ h l N a + C*Y^2*(S/D) := by
    rw [al]
    have rhs : C*(PrimeGaps.lToY l).maxRealAbs^2*(W.totient:ℝ)^k*N*(log R)^k/
        ((W:ℝ)^(k+1)*D) ≤ C*Y^2*(S/D) := by
      change _ ≤ C*Y^2*(((W.totient:ℝ)^k*N*(log R)^k/(W:ℝ)^(k+1))/D)
      rw [show C*(PrimeGaps.lToY l).maxRealAbs^2*(W.totient:ℝ)^k*N*(log R)^k/
          ((W:ℝ)^(k+1)*D) = C*(PrimeGaps.lToY l).maxRealAbs^2*(S/D) by dsimp [S,scale,PrimeGaps.mainScale,R,W,D]; ring]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ysq cp.le) (div_nonneg sn dp.le)
    linarith only [ma,rhs]
  have lbound := hl N hz l ls l.support (fun _ hv => Finsupp.mem_support_iff.mpr hv)
  have l2 : (∑ v ∈ l.support, |l v|)^2 ≤ K^2*(U*(Y^2*(S/D))) := by
    have upper : ∑ v ∈ l.support, |l v| ≤ K*Y*R*(log R)^(2*k) :=
      lbound.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left ymax kp.le) (zero_le_one.trans rp.le)) (pow_nonneg lp.le _))
    apply (pow_le_pow_left₀ (sum_nonneg fun _ _ => abs_nonneg _) upper 2).trans
    have eqn : (K*Y*R*(log R)^(2*k))^2 = K^2*(Y^2*R^2*(log R)^(4*k)) := by
      rw [show 4*k=(2*k)*2 by omega,pow_mul]; ring
    rw [eqn]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg K)
    apply truncErr.trans_eq
    dsimp [S,scale,PrimeGaps.mainScale,R,W,D,Y,radius]
    ring
  change B/ε ≤ D at low
  have coeff : B/D ≤ ε := (div_le_iff₀ dp).mpr (by linarith only [(div_le_iff₀ hε).mp low])
  apply (add_le_add mupper l2).trans
  have factor : C*Y^2*(S/D)+K^2*(U*(Y^2*(S/D))) = B/D*S := by dsimp [B]; ring
  linarith only [factor,mul_le_mul_of_nonneg_right coeff sn]

#print axioms first_transfer
end EgyptianWindow.AffineCRT

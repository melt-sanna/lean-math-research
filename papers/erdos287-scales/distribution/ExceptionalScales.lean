import PrimeTransfer
import PositiveReference
import PrimeGapsTheory.NumberTheory.Compatibility

open Finset Classical Filter Real
open scoped PrimeGaps
namespace EgyptianWindow.AffineCRT

private theorem presieve_covers (F : Finset ℕ) :
    ∀ᶠ N : ℕ in atTop, Covered F (PrimeGaps.sieveModulus N) := by
  have grow := PrimeGaps.D0_tendsto_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [grow.eventually_ge_atTop ((F.sup id:ℕ):ℝ)] with N large
  intro a ha p hp bound
  exact hp.dvd_W_iff_le_D₀.mpr ((by exact_mod_cast bound.trans (le_sup (f := id) ha) :
    (p:ℝ)≤(F.sup id:ℕ)).trans large)

private theorem presieve_gaps {k : ℕ} (h : Fin k → ℕ) (hi : Function.Injective h) :
    ∀ᶠ N : ℕ in atTop, CoversGaps h (PrimeGaps.sieveModulus N) := by
  have grow := PrimeGaps.D0_tendsto_atTop.comp tendsto_natCast_atTop_atTop
  have all : ∀ᶠ N : ℕ in atTop, ∀ i j : Fin k,
      ((((h i:ℤ)-h j).natAbs:ℕ):ℝ) ≤ PrimeGaps.D₀ N :=
    eventually_all.mpr fun i => eventually_all.mpr fun j => grow.eventually_ge_atTop _
  filter_upwards [all] with N large
  intro i j ne p hp pd
  have pos : 0<((h i:ℤ)-h j).natAbs := by
    apply Nat.pos_of_ne_zero
    intro zero
    have eqn := sub_eq_zero.mp (Int.natAbs_eq_zero.mp zero)
    exact ne (hi (by exact_mod_cast eqn))
  exact hp.dvd_W_iff_le_D₀.mpr ((by exact_mod_cast Nat.le_of_dvd pos pd :
    (p:ℝ)≤(((h i:ℤ)-h j).natAbs:ℕ)).trans (large i j))

/-- The complete fixed-slope sieve needed by the Egyptian-fraction
argument. All ingredients, including the distribution of primes, are proved. -/
theorem unconditional_margins : WeightMargins := by
  classical
  refine ⟨105,?_⟩
  intro F size apos
  let s : Fin 105 ≃ ↥F := (Fintype.equivFinOfCardEq (by simpa using size : Fintype.card ↥F=105)).symm
  let h : Fin 105 → ℕ := ⇑(PrimeGaps.H105.orderEmbOfFin PrimeGaps.card_H105)
  have himg : image h univ=PrimeGaps.H105 := PrimeGaps.H105.image_orderEmbOfFin_univ PrimeGaps.card_H105
  have hm : StrictMono h := (PrimeGaps.H105.orderEmbOfFin PrimeGaps.card_H105).strictMono
  have admF : (image h univ).Admissible := himg ▸ PrimeGaps.admissible_H105
  have adm : GPYSieveS1.IsAdmissible h := ⟨hm,admF⟩
  obtain ⟨θ,δ,c,tpos,half,dpos,trunc,cp,G,hG,hs,witness⟩ := EgyptianWindow.Reference.positive_reference
  let α := θ/2-δ
  have αpos : 0<α := sub_pos.mpr trunc
  have primes := fun (i : Fin 105) => prime_transfer (by decide) h hm.injective F s i
    (apos _ (s i).property) θ δ tpos half dpos trunc G hG hs (c/420) (by positivity)
  have first := first_transfer (by decide) h adm θ δ tpos half dpos trunc G hG hs (c/4) (by positivity)
  obtain ⟨Z,_,lcmcut⟩ := PrimeGaps.permissibleSupport_lcm_lt (fun _ : Fin 105 => 0) 0 θ δ
    (by linarith)
  apply eventually_atTop.mp
  filter_upwards [witness h adm,first,eventually_all.mpr primes,presieve_covers F,
    presieve_gaps h hm.injective,(eventually_ge_atTop Z).natCast_atTop,eventually_ge_atTop 2]
    with N href hf hprime covered gaps hz n
  let W := PrimeGaps.sieveModulus N
  let R := radius α N
  let l := smoothWeights G α N
  let S := scale 105 α N
  let d (v : Fin 105 → ℕ) (a : ℕ) : ℕ := if ha : a∈F then v (s.symm ⟨a,ha⟩) else 1
  have align (v) (_ : v∈l.support) (i) : d v (s i)=v i := by simp [d,(s i).property]
  have ls : l.HasPermissibleSupport ⌊R⌋₊ W := PrimeGaps.hasPermissibleSupport_l₀
  obtain ⟨a,valid⟩ := admF.exists_zmod_gcd_eq_one N
  have vs (v) (hv : v∈l.support) (i : Fin 105) :
      0<v i ∧ (v i).Coprime W := ⟨Nat.pos_of_ne_zero (squarefree_of_mem_permissibleSupport (ls hv) i).ne_zero,
        (ls.coprime_prod_W_of_ne_zero (Finsupp.mem_support_iff.mp hv)).of_dvd_left (dvd_prod_of_mem v (mem_univ i))⟩
  refine ⟨W,l.support,d,(l : (Fin 105 → ℕ) → ℝ),covered,PrimeGaps.W_pos,?_,?_,?_,?_⟩
  · intro v hv b hb; simpa [d,hb] using (vs v hv (s.symm ⟨b,hb⟩)).1
  · intro v hv b hb; simpa [d,hb] using (vs v hv (s.symm ⟨b,hb⟩)).2
  · intro b hb v hv e he
    simpa [blocks,d,hb] using (lcmcut N hz v e (ls hv) (ls he) (s.symm ⟨b,hb⟩)).le
  · have np : 1<(N:ℝ) := by exact_mod_cast (by omega : 1<N)
    have lp : 0<log R := log_pos (one_lt_rpow np αpos)
    have wp : 0<(W:ℝ) := by exact_mod_cast PrimeGaps.W_pos
    have phi : 0<(W.totient:ℝ) := PrimeGaps.totient_W_pos
    have sp : 0<S := by change 0<(W.totient:ℝ)^105*N*(log R)^105/(W:ℝ)^106; positivity
    have ref : c*S ≤ PrimeGaps.S₂ h l N a-PrimeGaps.S₁ h l N a := href a valid
    have up := hf a valid F s d align
    have low := sum_le_sum (s := (univ : Finset (Fin 105))) (fun i _ => hprime i a valid gaps d align)
    rw [sum_sub_distrib,PrimeGaps.sum_S₂m_eq_S₂,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at low
    have right : ∑ i : Fin 105, lowerPrime F W N (s i) l.support d l =
        ∑ b ∈ F, lowerPrime F W N b l.support d l := by
      rw [← F.sum_coe_sort, ← Equiv.sum_comp s]
    change PrimeGaps.S₂ h l N a - (105:ℝ)*(c/420*S) ≤ _ at low
    rw [right] at low
    change quadratic l.support d l (firstMain F W 0 N)+(∑ v ∈ l.support, |l v|)^2 ≤
      PrimeGaps.S₁ h l N a+c/4*S at up
    linarith only [up,low,ref,mul_pos cp sp]

/-- Indices of dyadic intervals containing an exceptional largest
denominator in Erdős problem 287 have upper Banach density zero. -/
theorem exceptional_scales_sparse : Sparse offendingBlock :=
  sparse_sequence_blocks_of_margins unconditional_margins

/-- Expanded acceptance statement. The threshold is independent of the
starting dyadic exponent, and a single offending sequence marks its block. -/
theorem exceptional_scales_uniform (d : ℕ) :
    ∃ X : ℕ, ∀ N ≥ X, ∀ L : ℕ,
      d * ((range N).filter (fun n => ∃ M : ℕ, 2^(L+n) ≤ M ∧ M < 2^(L+n+1) ∧
        ∃ (k : ℕ) (hk : 2≤k) (s : Fin k → ℕ), StrictMono s ∧ 1<s ⟨0,by omega⟩ ∧
          (∑ i, 1/(s i:ℝ))=1 ∧ s ⟨k-1,by omega⟩=M ∧ maxGap k s<3)).card < N :=
  exceptional_scales_sparse d

#print axioms unconditional_margins
#print axioms exceptional_scales_sparse
#print axioms exceptional_scales_uniform
end EgyptianWindow.AffineCRT

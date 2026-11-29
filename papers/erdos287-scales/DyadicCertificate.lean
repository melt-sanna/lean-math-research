import DyadicPrimeMoment
import Sequence
open Finset Classical
namespace EgyptianWindow.AffineCRT

noncomputable def lowerPrime {ι : Type*} (F : Finset ℕ) (W N m : ℕ) (L : Finset ι)
    (d : ι → ℕ → ℕ) (w : ι → ℝ) : ℝ :=
  quadratic L d w (primeMain F W m ((intervalCount (m*N) (2*(m*N)):ℝ)/m)) -
  quadratic L d (fun i => |w i|) (dyadicErr F W m N)

/-- A finite test for a prime pair in the fixed dyadic interval. -/
theorem dyadic_pair_of_margin {ι : Type*} (F : Finset ℕ) (W N : ℕ) (L : Finset ι)
    (d : ι → ℕ → ℕ) (w : ι → ℝ)
    (cw : Covered F W) (wp : 0<W) (np : 0<N) (ap : ∀ a ∈ F, 0<a)
    (dp : ∀ i ∈ L, ∀ a ∈ F, 0<d i a) (cop : ∀ i ∈ L, ∀ a ∈ F, (d i a).Coprime W)
    (cut : ∀ m ∈ F, ∀ i ∈ L, ∀ j ∈ L, blocks (d i) (d j) m ≤ N)
    (margin : quadratic L d w (firstMain F W 0 N) + (∑ i ∈ L, |w i|)^2 <
      ∑ m ∈ F, lowerPrime F W N m L d w) :
    ∃ t ∈ Ico N (2*N), ∃ a ∈ F, ∃ b ∈ F, a<b ∧ (a*t+1).Prime ∧ (b*t+1).Prime := by
  have eqn : Ioc (N-1) (2*N-1) = Ico N (2*N) := by
    ext; simp only [mem_Ico,mem_Ioc]; omega
  rw [←eqn]
  apply pair_of_excess F W (N-1) (2*N-1) L d w
  have fm := first_moment F W (N-1) (2*N-1) L d w (by omega) wp cw ap dp cop
  have diff : ((2*N-1:ℕ):ℝ)-((N-1:ℕ):ℝ)=(N:ℝ) := by
    rw [Nat.cast_sub (by omega),Nat.cast_sub (by omega),Nat.cast_mul]
    push_cast; ring
  have eqMain : firstMain F W (N-1) (2*N-1) = firstMain F W 0 N := by
    funext D; simp only [firstMain,diff,Nat.cast_zero,sub_zero]
  rw [eqMain] at fm
  apply lt_of_le_of_lt _ (lt_of_lt_of_le margin ?_)
  · linarith only [(abs_le.mp fm).2]
  · apply sum_le_sum
    intro m hm
    have h := (abs_le.mp (dyadic_moment F W m N L d w cw wp hm ap dp cop (cut m hm))).1
    have windows : primeWindow m (N-1) (2*N-1)=targetPrimes m N := by
      unfold targetPrimes primeWindow; rw [eqn]
    rw [windows]; unfold lowerPrime; linarith

/-- The outstanding analytic task in finite-sum form: find coefficients
with strictly positive margin at every sufficiently large dyadic scale. -/
def WeightMargins : Prop :=
  ∃ k : ℕ, ∀ F : Finset ℕ, F.card=k → (∀ a ∈ F, 0<a) →
    ∃ B : ℕ, ∀ N ≥ B, ∃ W : ℕ, ∃ L : Finset (Fin k → ℕ),
      ∃ d : (Fin k → ℕ) → ℕ → ℕ, ∃ w : (Fin k → ℕ) → ℝ,
      Covered F W ∧ 0<W ∧
      (∀ i ∈ L, ∀ a ∈ F, 0<d i a) ∧ (∀ i ∈ L, ∀ a ∈ F, (d i a).Coprime W) ∧
      (∀ m ∈ F, ∀ i ∈ L, ∀ j ∈ L, blocks (d i) (d j) m ≤ N) ∧
      quadratic L d w (firstMain F W 0 N) + (∑ i ∈ L, |w i|)^2 <
        ∑ m ∈ F, lowerPrime F W N m L d w

theorem fixedDyadic_of_margins (h : WeightMargins) : FixedDyadic := by
  obtain ⟨k,law⟩ := h
  refine ⟨k,fun F size ap => ?_⟩
  obtain ⟨B,hB⟩ := law F size ap
  refine ⟨B+1,fun N hn => ?_⟩
  obtain ⟨W,L,d,w,cw,wp,dp,cop,cut,margin⟩ := hB N (by omega)
  obtain ⟨t,ht,pr⟩ := dyadic_pair_of_margin F W N L d w cw wp (by omega) ap dp cop cut margin
  exact ⟨t,(mem_Ico.mp ht).1,(mem_Ico.mp ht).2.le,pr⟩

theorem sparse_sequence_blocks_of_margins (h : WeightMargins) : Sparse offendingBlock :=
  sparse_sequence_blocks_fixed (fixedDyadic_of_margins h)

#print axioms dyadic_pair_of_margin
#print axioms sparse_sequence_blocks_of_margins
end EgyptianWindow.AffineCRT

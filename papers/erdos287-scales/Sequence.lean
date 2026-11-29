import SieveTransfer
import Mathlib.Data.Real.Basic

open Finset
namespace EgyptianWindow

/-- The consecutive-gap statistic in the public formulation of Erdős 287. -/
def maxGap (k : ℕ) (s : Fin k → ℕ) : ℕ :=
  univ.sup (fun i : Fin (k-1) => s ⟨i.val+1,by omega⟩ - s ⟨i.val,by omega⟩)

/-- An offending increasing sequence with maximum M, using real reciprocals
as in the Formal Conjectures statement. -/
def offendingSequence (M : ℕ) : Prop :=
  ∃ (k : ℕ) (hk : 2 ≤ k) (s : Fin k → ℕ),
    StrictMono s ∧ 1 < s ⟨0,by omega⟩ ∧
    (∑ i : Fin k, 1/(s i : ℝ)) = 1 ∧ s ⟨k-1,by omega⟩ = M ∧ maxGap k s < 3

theorem not_good_of_offending {M : ℕ} (fault : offendingSequence M) : ¬Good M := by
  classical
  obtain ⟨k,hk,s,inc,lo,total,last,small⟩ := fault
  intro good
  let S := univ.image s
  have term (i : Fin k) : s i ∈ S := mem_image.mpr ⟨i,mem_univ _,rfl⟩
  have bound (n : ℕ) (hn : n ∈ S) : 2 ≤ n ∧ n ≤ M := by
    obtain ⟨i,_,rfl⟩ := mem_image.mp hn
    have low := inc.monotone (show (⟨0,by omega⟩ : Fin k) ≤ i by exact Nat.zero_le _)
    have hi := inc.monotone (show i ≤ (⟨k-1,by omega⟩ : Fin k) by
      change i.val ≤ k-1; have := i.isLt; omega)
    omega
  have rat : (∑ i : Fin k, (s i : ℚ)⁻¹) = 1 := by
    have re : ((∑ i : Fin k, (s i : ℚ)⁻¹ : ℚ) : ℝ) = 1 := by
      push_cast
      simpa only [one_div] using total
    exact_mod_cast re
  have sumS : (∑ n ∈ S, (n : ℚ)⁻¹) = 1 := by
    dsimp [S]
    rw [sum_image (fun i _ j _ h => inc.injective h)]
    exact rat
  obtain ⟨x,hx,y,hy,gap,no⟩ := good S (last ▸ term _) bound sumS
  obtain ⟨i,_,rfl⟩ := mem_image.mp hx
  obtain ⟨j,_,rfl⟩ := mem_image.mp hy
  have lt : i < j := inc.lt_iff_lt.mp (by omega)
  have iv : i.val < j.val := lt
  have jv := j.isLt
  let u : Fin k := ⟨i.val+1,by omega⟩
  have step : i < u := by change i.val < i.val+1; omega
  have eq : u = j := by
    rcases no (s u) (term u) with h | h
    · exact False.elim ((not_le_of_gt (inc step)) h)
    · have rel : j ≤ u := inc.le_iff_le.mp h
      apply Fin.ext; change j.val ≤ i.val+1 at rel; dsimp [u]; omega
  let v : Fin (k-1) := ⟨i.val,by omega⟩
  have upper : s u - s i ≤ maxGap k s :=
    le_sup (f := fun h : Fin (k-1) => s ⟨h.val+1,by omega⟩-s ⟨h.val,by omega⟩) (mem_univ v)
  rw [eq] at upper
  omega

def offendingBlock (j : ℕ) : Prop :=
  ∃ M, 2^j ≤ M ∧ M < 2^(j+1) ∧ offendingSequence M

theorem sparse_sequence_blocks_fixed (sieve : FixedDyadic) : Sparse offendingBlock := by
  apply sparse_iff.mpr
  intro dense
  have inc : ∀ j, offendingBlock j → badBlock j := by
    rintro j ⟨M,lo,up,off⟩
    exact ⟨M,lo,up,not_good_of_offending off⟩
  exact sparse_iff.mp (sparse_dyadic_blocks_fixed sieve) (dense_mono inc dense)

theorem sparse_sequence_blocks (sieve : AffineSieve) : Sparse offendingBlock :=
  sparse_sequence_blocks_fixed (fixed_of_short (shortPrimes_of_affineSieve sieve))

#print axioms sparse_sequence_blocks_fixed
#print axioms sparse_sequence_blocks
end EgyptianWindow

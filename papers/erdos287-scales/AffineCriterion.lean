import AffinePrimeMoment
open Finset Classical
namespace EgyptianWindow.AffineCRT
open EgyptianWindow.AffineCounts

/-- All primes up to an integer endpoint. -/
noncomputable def piCount (x : ℕ) : ℝ := (primeProgression x 1 0).card

/-- Maximum absolute error over *reduced* residue classes; including zero
in the maximum also gives the harmless value zero when the index set is empty. -/
noncomputable def maxError (x q : ℕ) : ℝ :=
  let S := ((range q).filter (fun r => r.Coprime q)).image fun r =>
    |((primeProgression x q r).card : ℝ) - piCount x / q.totient|
  (insert 0 S).max' (insert_nonempty ..)

theorem error_bound (x q r : ℕ) (hq : 0<q) (hr : r.Coprime q) :
    |((primeProgression x q r).card : ℝ) - piCount x/q.totient| ≤ maxError x q := by
  have co : (r%q).Coprime q := by
    change (r%q).gcd q=1
    rw [←Nat.gcd_rec q r]
    exact hr.symm
  have setEq : primeProgression x q (r%q) = primeProgression x q r := by
    ext n
    simp only [primeProgression,mem_filter]
    exact and_congr_right fun _ => and_congr_left fun _ =>
      ⟨fun e => e.trans (Nat.mod_modEq r q),fun e => e.trans (Nat.mod_modEq r q).symm⟩
  apply le_max'
  exact mem_insert_of_mem (mem_image.mpr ⟨r%q,mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hq),co⟩,
    by rw [setEq]⟩)

/-- A positive weighted excess forces two different prime-producing slopes
at a common point of the specified interval. -/
theorem pair_of_excess {ι : Type*} (F : Finset ℕ) (W X Y : ℕ) (L : Finset ι)
    (d : ι → ℕ → ℕ) (w : ι → ℝ)
    (excess : moment (Ioc X Y) F W L d w < ∑ m ∈ F, moment (primeWindow m X Y) F W L d w) :
    ∃ t ∈ Ioc X Y, ∃ a ∈ F, ∃ b ∈ F, a<b ∧ (a*t+1).Prime ∧ (b*t+1).Prime := by
  by_contra! no
  let v (n : ℕ) := (∑ i ∈ L, if Row F W (d i) n then w i else 0)^2
  have cap (n : ℕ) (hn : n ∈ Ioc X Y) : (F.filter (fun m => (m*n+1).Prime)).card ≤ 1 := by
    apply card_le_one.mpr
    intro a ha b hb
    obtain ⟨fa,pa⟩ := mem_filter.mp ha
    obtain ⟨fb,pb⟩ := mem_filter.mp hb
    rcases lt_trichotomy a b with h | h | h
    · exact False.elim (no n hn a fa b fb h pa pb)
    · exact h
    · exact False.elim (no n hn b fb a fa h pb pa)
  apply (not_le_of_gt excess)
  unfold moment primeWindow
  simp_rw [sum_filter]
  rw [sum_comm]
  apply sum_le_sum
  intro n hn
  change (∑ m ∈ F, if (m*n+1).Prime then v n else 0) ≤ v n
  rw [←sum_filter,sum_const,nsmul_eq_mul]
  have hcap : (((F.filter fun m => (m*n+1).Prime).card : ℕ) : ℝ) ≤ 1 := by exact_mod_cast cap n hn
  exact (mul_le_mul_of_nonneg_right hcap (sq_nonneg _)).trans_eq (one_mul _)

/-- A sufficient finite inequality with ordinary prime counting errors and
explicit main terms. No analytic hypothesis occurs in this implication. -/
theorem pair_of_main_terms {ι : Type*} (F : Finset ℕ) (W X Y : ℕ) (L : Finset ι)
    (d : ι → ℕ → ℕ) (w : ι → ℝ)
    (cw : Covered F W) (wp : 0<W) (xy : X≤Y) (ap : ∀ a ∈ F, 0<a)
    (dp : ∀ i ∈ L, ∀ a ∈ F, 0<d i a) (cop : ∀ i ∈ L, ∀ a ∈ F, (d i a).Coprime W)
    (cut : ∀ m ∈ F, ∀ i ∈ L, ∀ j ∈ L, blocks (d i) (d j) m ≤ X)
    (margin : quadratic L d w (firstMain F W X Y) + (∑ i ∈ L, |w i|)^2 <
      ∑ m ∈ F, (quadratic L d w (primeMain F W m ((piCount (m*Y+1)-piCount (m*X+1))/m))
        - quadratic L d (fun i => |w i|) (primeError F W m X Y maxError))) :
    ∃ t ∈ Ioc X Y, ∃ a ∈ F, ∃ b ∈ F, a<b ∧ (a*t+1).Prime ∧ (b*t+1).Prime := by
  apply pair_of_excess F W X Y L d w
  apply lt_of_le_of_lt _ (lt_of_lt_of_le margin ?_)
  · have h := (abs_le.mp (first_moment F W X Y L d w xy wp cw ap dp cop)).2
    linarith
  · apply sum_le_sum
    intro m hm
    have h := (abs_le.mp (prime_moment F W X Y m L d w cw wp xy hm ap dp cop (cut m hm)
      piCount maxError (fun x _ => error_bound (m*x+1)))).1
    linarith

#print axioms pair_of_main_terms
end EgyptianWindow.AffineCRT

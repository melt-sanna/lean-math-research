import RoundHits

open Finset Real BernoulliBits RoundGraph RoundHits
namespace RoundStep
variable {V J : Type*} [Fintype V] [DecidableEq V]

def covered (E : Finset (Finset V)) (A : Finset V) : Prop := ∃ P ∈ E, P ⊆ A

noncomputable def pending (I : Finset J) (E : J → Finset (Finset V)) (A : Finset V) : Finset J := by
  classical
  exact I.filter (fun g => ¬covered (E g) A)

/-- The three numerical budgets are separated from the estimate within a
round. This lets the iteration use rational degree and matching thresholds. -/
structure Budget (C : ℕ) (D D' z z' u u' r a ε β n : ℝ) : Prop where
  degree_nonneg : 0 ≤ D
  matches_pos : 0 < z
  next_uncovered_pos : 0 < u'
  rate_pos : 0 < r
  rate_lt : r < 1
  sparse : r*(D+1) ≤ 1/4
  overlap : 4*r*C ≤ 1/2
  exponent_pos : 0 < a
  slack_pos : 0 < ε
  fraction_pos : 0 < β
  degree_linear : 2*a*(C+1) ≤ ε
  degree_quadratic : 16*a*(C+1)*D ≤ ε^2
  match_linear : 2*a*(D+1) ≤ β*z
  match_quadratic : 16*a*(D+1) ≤ β^2*z
  degree_next : D/(2*(1-r))+ε ≤ D'
  match_next : z' ≤ (1/4-β)*z
  fraction_small : β ≤ 1/4
  exceptional : (2*n)*exp (-a) ≤ 1/2
  uncovered : (2/(z*r^2)+8*r*C)*u ≤ u'/4

private theorem avg_filter {W X : Type*} [DecidableEq W] (p : W → ℝ) (l : List W) (F : Finset X) (f : X → Finset W → Prop) [∀ x S, Decidable (f x S)]
      (b : ℝ) (per : ∀ x ∈ F, avg p l (fun S => if f x S then 1 else 0) ≤ b) :
      avg p l (fun S => ((F.filter (fun x => f x S)).card:ℝ)) ≤ F.card*b := by
    have eqn (S : Finset W) : ((F.filter (fun x => f x S)).card:ℝ) =
        ∑ x ∈ F, if f x S then 1 else 0 := by rw [←sum_filter]; simp
    simp_rw [eqn,BernoulliBits.sum]
    simpa using sum_le_sum per

theorem step (H : V → Finset V) (I : Finset J) (E : J → Finset (Finset V)) (C : ℕ)
    (symm : ∀ a b, a ∈ H b ↔ b ∈ H a)
    (codeg : ∀ a b, a ≠ b → (H a∩H b).card ≤ C)
    (sz : ∀ g ∈ I, ∀ P ∈ E g, P.card=2)
    (matchings : ∀ g ∈ I, ∀ P ∈ E g, ∀ Q ∈ E g, P ≠ Q → Disjoint P Q)
    (nonedge : ∀ g ∈ I, ∀ P ∈ E g, ∀ x ∈ P, ∀ y ∈ P, y ∉ H x)
    {D D' z z' u u' r a ε β n : ℝ} (B : Budget C D D' z z' u u' r a ε β n)
    (deg : ∀ v, ((H v).card:ℝ) ≤ D)
    (large : ∀ g ∈ I, z ≤ ((E g).card:ℝ))
    (hn : (Fintype.card V:ℝ) ≤ n) (hI : (I.card:ℝ) ≤ n) (hu : (I.card:ℝ) ≤ u) :
    ∃ S : Finset (V×Bool),
      (∀ v, ((H v∩free H ∅ S).card:ℝ) ≤ D') ∧
      (∀ g ∈ I, z' ≤ (((E g).filter (fun P => P ⊆ free H ∅ S)).card:ℝ)) ∧
      ((pending I E (chosen H S)).card:ℝ) < u' := by
  classical
  let p := bias H r
  let l := bits V
  let dBad (S : Finset (V×Bool)) := univ.filter (fun v : V => D' < ((H v∩free H ∅ S).card:ℝ))
  let mBad (S : Finset (V×Bool)) := I.filter (fun g => (((E g).filter (fun P => P ⊆ free H ∅ S)).card:ℝ) < z')
  let left (S : Finset (V×Bool)) := pending I E (chosen H S)
  have hp := valid_bias H r D B.rate_pos.le B.rate_lt.le deg (by linarith [B.sparse])
  have hd : avg p l (fun S => ((dBad S).card:ℝ)) ≤ (Fintype.card V)*exp (-a) := by
    apply le_trans (avg_filter p l (univ : Finset V) (fun v S => D' < ((H v∩free H ∅ S).card:ℝ)) (exp (-a)) ?_) (by simp)
    intro v _
    have H' := degree_tail H v C symm codeg r D a ε B.rate_pos.le B.rate_lt deg
      (by linarith [B.sparse]) B.exponent_pos B.slack_pos B.degree_linear B.degree_quadratic
    apply le_trans _ H'
    apply mono hp
    intro S _
    split_ifs <;> linarith [B.degree_next]
  have hm : avg p l (fun S => ((mBad S).card:ℝ)) ≤ I.card*exp (-a) := by
    apply avg_filter p l I (fun g S => (((E g).filter (fun P => P ⊆ free H ∅ S)).card:ℝ) < z') (exp (-a))
    intro g hg
    have hbig := large g hg
    have hpos : (0:ℝ) < (E g).card := B.matches_pos.trans_le hbig
    have H' := pair_tail H (E g) symm (matchings g hg) (sz g hg) r D a β B.rate_pos.le B.rate_lt deg
      (by linarith [B.sparse]) B.exponent_pos B.fraction_pos (card_pos.mp (by exact_mod_cast hpos))
      (B.match_linear.trans (mul_le_mul_of_nonneg_left hbig B.fraction_pos.le))
      (B.match_quadratic.trans (mul_le_mul_of_nonneg_left hbig (sq_nonneg β)))
    apply le_trans _ H'
    apply mono hp
    intro S _
    split_ifs <;> nlinarith [B.match_next,
      mul_le_mul_of_nonneg_left hbig (sub_nonneg.mpr B.fraction_small)]
  let δ := 2/(z*r^2)+8*r*C
  have hδ : 0 ≤ δ := by dsimp [δ]; have := B.matches_pos; have := B.rate_pos; positivity
  have hl : avg p l (fun S => ((left S).card:ℝ)) ≤ I.card*δ := by
    apply avg_filter p l I (fun g S => ¬covered (E g) (chosen H S)) δ
    intro g hg
    have hbig := large g hg
    have hpos := B.matches_pos.trans_le hbig
    have H' := miss_chosen H (E g) C codeg (sz g hg) (card_pos.mp (by exact_mod_cast hpos))
      (nonedge g hg) (matchings g hg) r D B.rate_pos B.rate_lt B.degree_nonneg deg B.sparse B.overlap
    have eqn (S : Finset (V×Bool)) :
        (if ¬covered (E g) (chosen H S) then (1:ℝ) else 0) =
        (if ∃ P ∈ E g, P ⊆ chosen H S then 0 else 1) := by
      unfold covered
      split_ifs <;> simp_all
    simp_rw [eqn]
    apply H'.trans
    have hzr : 0 < z*r^2 := mul_pos B.matches_pos (sq_pos_of_pos B.rate_pos)
    have HH := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 2) hzr
      (mul_le_mul_of_nonneg_right hbig (sq_nonneg r))
    dsimp only [δ]; linarith
  let cost (S : Finset (V×Bool)) := ((dBad S).card:ℝ)+(((mBad S).card:ℝ)+(1/u')*((left S).card:ℝ))
  have Avg : avg p l cost < 1 := by
    change avg p l (fun S => _+(_+_*_)) < _
    rw [BernoulliBits.add,BernoulliBits.add,BernoulliBits.smul]
    have hdl := mul_le_mul_of_nonneg_right hn (exp_pos (-a)).le
    have hml := mul_le_mul_of_nonneg_right hI (exp_pos (-a)).le
    have hll := hl.trans ((mul_le_mul_of_nonneg_right hu hδ).trans (by
      dsimp [δ]; simpa only [mul_comm] using B.uncovered))
    have hu' := B.next_uncovered_pos
    have hc := mul_le_mul_of_nonneg_left hll (one_div_pos.mpr hu').le
    have eqn : (1/u')*(u'/4) = 1/4 := by field_simp
    rw [eqn] at hc
    linarith [B.exceptional]
  obtain ⟨S,_,hS⟩ := exists_le_of_avg_lt p hp l cost 1 Avg
  have hu' := B.next_uncovered_pos
  change ((dBad S).card:ℝ)+(((mBad S).card:ℝ)+(1/u')*((left S).card:ℝ)) < 1 at hS
  have nn : 0 ≤ (1/u')*((left S).card:ℝ) := by positivity
  have d0 : (dBad S).card=0 := by
    by_contra! hh
    have : (1:ℝ) ≤ (dBad S).card := by exact_mod_cast (show 1 ≤ (dBad S).card by omega)
    linarith [show (0:ℝ) ≤ (mBad S).card by positivity]
  have m0 : (mBad S).card=0 := by
    by_contra! hh
    have : (1:ℝ) ≤ (mBad S).card := by exact_mod_cast (show 1 ≤ (mBad S).card by omega)
    linarith [show (0:ℝ) ≤ (dBad S).card by positivity]
  refine ⟨S,?_,?_,?_⟩
  · intro v; by_contra! hh
    have hv : v ∈ dBad S := mem_filter.mpr ⟨mem_univ _,hh⟩
    apply notMem_empty v; rwa [←card_eq_zero.mp d0]
  · intro g hg; by_contra! hh
    have hv : g ∈ mBad S := mem_filter.mpr ⟨hg,hh⟩
    apply notMem_empty g; rwa [←card_eq_zero.mp m0]
  · rw [d0,m0] at hS
    have H' : ((left S).card:ℝ)/u' < 1 := by simpa [div_eq_inv_mul] using hS
    exact (div_lt_one hu').mp H'

#print axioms step
end RoundStep

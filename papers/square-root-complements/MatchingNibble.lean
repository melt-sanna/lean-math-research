import BernoulliBits
import Mathlib.Algebra.Order.Ring.Pow

open Finset Real BernoulliBits
namespace MatchingNibble
variable {V I : Type*} [DecidableEq V] [DecidableEq I]

private theorem bernoulli_lower (r : ℝ) (hr : r ≤ 1) (k : ℕ) :
    1-r*k ≤ (1-r)^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have H := mul_le_mul_of_nonneg_right ih (by linarith : 0 ≤ 1-r)
    rw [pow_succ]; push_cast
    nlinarith [mul_nonneg (sq_nonneg r) (Nat.cast_nonneg k)]

private theorem impossible (l : List V) (p : V → ℝ) (Y N : Finset V)
    (h : ¬Disjoint Y N) : avg p l (test Y N) = 0 := by
  rw [support (g := fun _ => (0:ℝ)) l (fun S _ => ?_), const]
  apply if_neg
  intro ⟨hy,hn⟩
  exact h (hn.symm.mono_left hy)

private theorem joint (l : List V) (hl : l.Nodup) (r : ℝ)
    (hr : 0 ≤ r) (hr' : r ≤ 1) (P Q B C : Finset V)
    (hp : P ⊆ l.toFinset) (hq : Q ⊆ l.toFinset) (hb : B ⊆ l.toFinset) (hc : C ⊆ l.toFinset)
    (hpq : Disjoint P Q) (k : ℕ) (hover : (B∩C).card ≤ k) (small : r*k ≤ 1/2) :
    avg (fun _ => r) l (fun S => test P B S * test Q C S) ≤
      (1+2*r*k)*(r^P.card*(1-r)^B.card)*(r^Q.card*(1-r)^C.card) := by
  simp_rw [test_mul]
  by_cases hd : Disjoint (P∪Q) (B∪C)
  · rw [cylinder l hl _ _ (union_subset hp hq) (union_subset hb hc) hd]
    simp only [prod_const,card_union_of_disjoint hpq,pow_add]
    let a := (1-r)^(B∪C).card
    let m := (B∩C).card
    have hm : r*m ≤ r*k := mul_le_mul_of_nonneg_left (by exact_mod_cast hover) hr
    have lower := bernoulli_lower r hr' m
    have comp : (1-r)^B.card*(1-r)^C.card = a*(1-r)^m := by
      dsimp [a,m]
      rw [←pow_add,←pow_add,card_union_add_card_inter]
    have ha : 0 ≤ a := pow_nonneg (by linarith) _
    have hk : 0 ≤ r*(k:ℝ) := by positivity
    have hlb : 1 ≤ (1+2*r*k)*(1-r)^m := by
      have e := mul_le_mul_of_nonneg_left (show 1-r*k ≤ (1-r)^m by linarith)
        (show 0 ≤ 1+2*r*k by positivity)
      nlinarith [mul_nonneg hk (show 0 ≤ 1-2*(r*k) by linarith)]
    have key : a ≤ (1+2*r*k)*((1-r)^B.card*(1-r)^C.card) := by
      rw [comp]
      nlinarith [mul_le_mul_of_nonneg_left hlb ha]
    have H := mul_le_mul_of_nonneg_left key (show 0 ≤ r^P.card*r^Q.card by positivity)
    dsimp [a] at H
    linarith only [H]
  · rw [impossible l _ _ _ hd]
    have h : 0 ≤ 1-r := by linarith
    positivity

/-- Each successful edge needs two marks and no mark in its blocking
neighborhood. Distinct edges of this matching have disjoint endpoints.
The bound allows arbitrary dependence between the blocking neighborhoods. -/
theorem miss (l : List V) (hl : l.Nodup) (r : ℝ) (hr : 0 < r) (hr' : r ≤ 1)
    (E : Finset I) (P B : I → Finset V) (k d : ℕ)
    (hE : E.Nonempty)
    (ends : ∀ i ∈ E, (P i).card = 2)
    (hp : ∀ i ∈ E, P i ⊆ l.toFinset) (hb : ∀ i ∈ E, B i ⊆ l.toFinset)
    (nonedge : ∀ i ∈ E, Disjoint (P i) (B i))
    (matching : ∀ i ∈ E, ∀ j ∈ E, i ≠ j → Disjoint (P i) (P j))
    (bound : ∀ i ∈ E, (B i).card ≤ d)
    (overlap : ∀ i ∈ E, ∀ j ∈ E, i ≠ j → (B i∩B j).card ≤ k)
    (sparse : r*d ≤ 1/2) (small : r*k ≤ 1/2) :
    avg (fun _ => r) l (fun S => if (∑ i ∈ E, test (P i) (B i) S) = 0 then (1:ℝ) else 0) ≤
      2/((E.card:ℝ)*r^2)+2*r*k := by
  classical
  let p : V → ℝ := fun _ => r
  let Z (S : Finset V) := ∑ i ∈ E, test (P i) (B i) S
  let w (i : I) := r^(P i).card*(1-r)^(B i).card
  let μ := ∑ i ∈ E, w i
  have hprob (v : V) : 0 ≤ p v ∧ p v ≤ 1 := ⟨hr.le,hr'⟩
  have one (i : I) (hi : i ∈ E) : avg p l (test (P i) (B i)) = w i := by
    rw [cylinder l hl _ _ (hp i hi) (hb i hi) (nonedge i hi)]; simp [p,w]
  have E1 : avg p l Z = μ := (BernoulliBits.sum l E _).trans (sum_congr rfl one)
  have lower (i : I) (hi : i ∈ E) : r^2/2 ≤ w i := by
    have cmp := mul_le_mul_of_nonneg_left (show ((B i).card:ℝ) ≤ d by exact_mod_cast bound i hi) hr.le
    have H := bernoulli_lower r hr' (B i).card
    dsimp [w]; rw [ends i hi]
    nlinarith [mul_le_mul_of_nonneg_left (show (1:ℝ)/2 ≤ (1-r)^(B i).card by linarith) (sq_nonneg r)]
  have hμ : (E.card:ℝ)*r^2/2 ≤ μ := by
    have H := sum_le_sum lower
    simpa [μ,mul_div_assoc] using H
  have hcE : (0:ℝ) < E.card := by exact_mod_cast card_pos.mpr hE
  have posμ : 0 < μ := lt_of_lt_of_le (by positivity) hμ
  have nn (i : I) : 0 ≤ w i := mul_nonneg (pow_nonneg hr.le _) (pow_nonneg (by linarith) _)
  let K := 1+2*r*k
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have E2 : avg p l (fun S => Z S * Z S) ≤ μ+K*μ^2 := by
    calc
      _ = ∑ i ∈ E, ∑ j ∈ E, avg p l (fun S => test (P i) (B i) S * test (P j) (B j) S) := by
        simp only [Z,sum_mul,mul_sum,BernoulliBits.sum]
        exact sum_comm
      _ ≤ ∑ i ∈ E, ∑ j ∈ E, ((if i=j then w i else 0)+K*w i*w j) := by
        apply sum_le_sum
        intro i hi
        apply sum_le_sum
        intro j hj
        by_cases he : i=j
        · subst j
          simp only [test_mul,union_self,if_true,one i hi]
          linarith [mul_nonneg (mul_nonneg hK (nn i)) (nn i)]
        · simp only [if_neg he]
          simpa only [zero_add] using joint l hl r hr.le hr' _ _ _ _
            (hp _ hi) (hp _ hj) (hb _ hi) (hb _ hj) (matching _ hi _ hj he) k (overlap _ hi _ hj he) small
      _ = _ := by
        simp only [sum_add_distrib,←mul_sum]
        simp only [sum_ite_eq]
        simp [μ,sq,mul_assoc,←sum_mul,←mul_sum]
  let missProb := avg p l (fun S => if Z S = 0 then (1:ℝ) else 0)
  have var : μ^2*missProb ≤ avg p l (fun S => Z S * Z S) - μ^2 := by
    have H := mono hprob l (f := fun S => μ^2 * (if Z S = 0 then (1:ℝ) else 0))
      (g := fun S => Z S*Z S+((-2*μ)*Z S+μ^2))
      (fun S _ => by split_ifs with h <;> nlinarith [sq_nonneg (Z S-μ)])
    rw [smul,BernoulliBits.add,BernoulliBits.add,smul,const,E1] at H
    dsimp only [missProb]
    linarith
  have intermediate : missProb ≤ 1/μ+2*r*k := by
    dsimp only [K] at E2
    apply (mul_le_mul_iff_right₀ (sq_pos_of_pos posμ)).mp
    have he : μ^2*(1/μ) = μ := by field_simp
    rw [mul_add,he]
    nlinarith
  have reciprocal : 1/μ ≤ 2/((E.card:ℝ)*r^2) := by
    apply (div_le_div_iff₀ posμ (by positivity)).mpr
    linarith
  exact intermediate.trans (by linarith)

#print axioms miss
end MatchingNibble

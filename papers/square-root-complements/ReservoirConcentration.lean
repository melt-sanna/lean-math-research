import MatchingNibble

open Finset Real BernoulliBits
namespace ReservoirConcentration
variable {V I : Type*} [DecidableEq V]

def load (E : Finset I) (H : I → Finset V) (v : V) : ℕ :=
  (E.filter fun i => v ∈ H i).card

theorem incidence (E : Finset I) (H : I → Finset V) (U : Finset V) (h : ℕ)
    (row : ∀ i ∈ E, (H i).card ≤ h) :
    ∑ v ∈ U, load E H v ≤ E.card*h := by
  classical
  calc
    _ = ∑ v ∈ U, ∑ i ∈ E, if v ∈ H i then 1 else 0 := by
      apply sum_congr rfl; intro v _; rw [←sum_filter]; simp [load]
    _ = ∑ i ∈ E, ∑ v ∈ U, if v ∈ H i then 1 else 0 := sum_comm
    _ ≤ ∑ _i ∈ E, h := by
      apply sum_le_sum; intro i hi
      rw [←sum_filter]; simp only [sum_const,nsmul_eq_mul,mul_one,Nat.cast_id]
      exact (card_le_card (show U.filter (fun v => v ∈ H i) ⊆ H i from fun _ hv => (mem_filter.mp hv).2)).trans (row i hi)
    _ = _ := by simp

def count (E : Finset I) (Y N : I → Finset V) (S : Finset V) : ℝ :=
  ∑ i ∈ E, test (Y i) (N i) S

theorem flip (E : Finset I) (Y N : I → Finset V) (S : Finset V) (v : V) :
    |count E Y N (insert v S)-count E Y N S| ≤ load E (fun i => Y i∪N i) v := by
  classical
  have each (i : I) :
      |test (Y i) (N i) (insert v S)-test (Y i) (N i) S| ≤
        if v ∈ Y i∪N i then (1:ℝ) else 0 := by
    by_cases hv : v ∈ Y i∪N i
    · simp only [if_pos hv,test]; split_ifs <;> norm_num
    · have hny : v ∉ Y i := fun hh => hv (mem_union_left _ hh)
      have hnn : v ∉ N i := fun hh => hv (mem_union_right _ hh)
      have eqY : Y i ⊆ insert v S ↔ Y i ⊆ S := by
        refine ⟨fun h u hu => ?_,fun h => h.trans (subset_insert _ _)⟩
        rcases mem_insert.mp (h hu) with h' | h'
        · exact (hny (h' ▸ hu)).elim
        · exact h'
      simp [test,hv,eqY,hnn,Finset.disjoint_insert_right]
  calc
    _ ≤ ∑ i ∈ E, |test (Y i) (N i) (insert v S)-test (Y i) (N i) S| := by
      dsimp only [count]; rw [←sum_sub_distrib]; exact Finset.abs_sum_le_sum_abs .. 
    _ ≤ _ := sum_le_sum (fun i _ => each i)
    _ = _ := by rw [←sum_filter]; simp [load]

/-- A two-sided tail test with a variance budget and a bound on the largest
bit influence. Both quantities use the actual incidence pattern. -/
theorem tails (p : V → ℝ) (hp : ∀ v, 0 ≤ p v ∧ p v ≤ 1)
    (l : List V) (hl : l.Nodup) (E : Finset I) (Y N : I → Finset V)
    (a ε : ℝ) (ha : 0 < a) (he : 0 < ε)
    (one : ∀ v ∈ l, 2*a*(load E (fun i => Y i∪N i) v:ℝ) ≤ ε)
    (quad : 4*a*(∑ v ∈ l.toFinset, p v*(1-p v)*(load E (fun i => Y i∪N i) v:ℝ)^2) ≤ ε^2) :
    let f := count E Y N
    let μ := avg p l f
    avg p l (fun S => if μ+ε ≤ f S then (1:ℝ) else 0) ≤ exp (-a) ∧
    avg p l (fun S => if f S ≤ μ-ε then (1:ℝ) else 0) ≤ exp (-a) := by
  classical
  let c (v : V) : ℝ := load E (fun i => Y i∪N i) v
  let t := 2*a/ε
  have ht : 0 < t := by dsimp [t]; positivity
  have sc (v : V) (hv : v ∈ l) : t*c v ≤ 1 := by
    dsimp [t]; rw [div_mul_eq_mul_div]
    exact (div_le_one he).mpr (one _ hv)
  have small :
      ∑ v ∈ l.toFinset, p v*(1-p v)*(t*c v)^2 ≤ a := by
    have id : (∑ v ∈ l.toFinset, p v*(1-p v)*(t*c v)^2) =
        t^2*(∑ v ∈ l.toFinset, p v*(1-p v)*(c v)^2) := by
      rw [mul_sum]; exact sum_congr rfl (fun v _ => by ring)
    rw [id]
    dsimp only [t]; rw [div_pow,div_mul_eq_mul_div]
    apply (div_le_iff₀ (sq_pos_of_pos he)).mpr
    have H := mul_le_mul_of_nonneg_left quad ha.le
    dsimp [c]; linarith
  have generic (f : Finset V → ℝ)
      (lip : ∀ v ∈ l, ∀ S ⊆ l.toFinset, |f (insert v S)-f S| ≤ c v) :
      avg p l (fun S => if avg p l f+ε ≤ f S then (1:ℝ) else 0) ≤ exp (-a) := by
    apply (upper_tail hp l hl f c (fun v _ => Nat.cast_nonneg _) lip t _ ht.le sc).trans
    apply exp_le_exp.mpr
    have H : t*ε = 2*a := by dsimp [t]; field_simp
    linarith [show t*(avg p l f-(avg p l f+ε)) = -(t*ε) by ring]
  constructor
  · exact generic _ (fun v _ S _ => flip E Y N S v)
  · let f := count E Y N
    have H := generic (fun S => -1*f S) (fun v _ S _ => by
      rw [←mul_sub,abs_mul]; simpa [f,c] using flip E Y N S v)
    rw [BernoulliBits.smul] at H
    convert H using 2 with S
    simp only [neg_one_mul]
    funext S
    split_ifs with h₁ h₂ h₂ <;> first | rfl | (exfalso; dsimp [f] at *; linarith)

#print axioms tails

/-- Total weighted incidences charge each input bit only where it is read. -/
theorem weighted_cost (p : V → ℝ) (hp : ∀ v, 0 ≤ p v ∧ p v ≤ 1)
    (U : Finset V) (E : Finset I) (H : I → Finset V) (K b : ℝ)
    (hK : 0 ≤ K) (reads : ∀ v ∈ U, (load E H v:ℝ) ≤ K)
    (size : ∀ i ∈ E, (∑ v ∈ H i, p v) ≤ b) :
    (∑ v ∈ U, p v*(1-p v)*(load E H v:ℝ)^2) ≤ K*(E.card*b) := by
  classical
  have hi (v : V) (hv : v ∈ U) : p v*(1-p v)*(load E H v:ℝ)^2 ≤ K*(p v*load E H v) := by
    let c : ℝ := load E H v
    have h0 : 0 ≤ c := Nat.cast_nonneg _
    have cap : c ≤ K := reads _ hv
    change p v*(1-p v)*c^2 ≤ K*(p v*c)
    calc
      _ ≤ p v*c^2 := mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (p v)]) (sq_nonneg c)
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left cap (mul_nonneg (hp v).1 h0)]
  apply (sum_le_sum hi).trans
  rw [←mul_sum]
  apply mul_le_mul_of_nonneg_left _ hK
  calc
    _ = ∑ v ∈ U, ∑ i ∈ E, if v ∈ H i then p v else 0 := by
      apply sum_congr rfl; intro v _
      rw [←sum_filter]; simp [load,mul_comm]
    _ = ∑ i ∈ E, ∑ v ∈ U, if v ∈ H i then p v else 0 := sum_comm
    _ ≤ ∑ _i ∈ E, b := by
      apply sum_le_sum; intro i hi
      rw [←sum_filter]
      apply le_trans _ (size i hi)
      exact sum_le_sum_of_subset_of_nonneg (fun v hv => (mem_filter.mp hv).2) (fun v _ _ => (hp v).1)
    _ = _ := by simp

theorem read_tails (p : V → ℝ) (hp : ∀ v, 0 ≤ p v ∧ p v ≤ 1)
    (l : List V) (hl : l.Nodup) (E : Finset I) (Y N : I → Finset V)
    (K b a ε : ℝ) (hK : 0 ≤ K) (ha : 0 < a) (he : 0 < ε)
    (reads : ∀ v ∈ l, (load E (fun i => Y i∪N i) v:ℝ) ≤ K)
    (size : ∀ i ∈ E, (∑ v ∈ Y i∪N i, p v) ≤ b)
    (linear : 2*a*K ≤ ε) (quad : 4*a*(K*(E.card*b)) ≤ ε^2) :
    let f := count E Y N
    let μ := avg p l f
    avg p l (fun S => if μ+ε ≤ f S then (1:ℝ) else 0) ≤ exp (-a) ∧
    avg p l (fun S => if f S ≤ μ-ε then (1:ℝ) else 0) ≤ exp (-a) := by
  apply tails p hp l hl E Y N a ε ha he
  · exact fun v hv => (mul_le_mul_of_nonneg_left (reads v hv) (by positivity)).trans linear
  · exact (mul_le_mul_of_nonneg_left (weighted_cost p hp l.toFinset E _ K b hK
      (fun v hv => reads v (by simpa using hv)) size) (by positivity)).trans quad

#print axioms read_tails
end ReservoirConcentration

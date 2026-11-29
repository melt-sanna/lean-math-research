import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! Finite determination of binomial transforms of GKP rows. -/
namespace GKP
open Finset Polynomial
variable {R : Type*} [CommRing R]

abbrev Seq (R : Type*) := ℕ → R
def sh (f : Seq R) : Seq R := fun n => f (n+1)
def prod (f g : Seq R) : ℕ → R
  | 0 => f 0 * g 0
  | n+1 => prod (sh f) g n + prod f (sh g) n

private theorem prod_add (f g h : Seq R) (n : ℕ) :
    prod (fun k => f k + g k) h n = prod f h n + prod g h n := by
  induction n generalizing f g h with
  | zero => simp [prod, add_mul]
  | succ n ih =>
    change prod (fun k => sh f k + sh g k) h n + prod (fun k => f k + g k) (sh h) n = _
    rw [ih, ih]; simp only [prod]; ring

private theorem prod_scale (a : R) (f g : Seq R) (n : ℕ) :
    prod (fun k => a * f k) g n = a * prod f g n := by
  induction n generalizing f g with
  | zero => simp [prod, mul_assoc]
  | succ n ih =>
    change prod (fun k => a * sh f k) g n + prod (fun k => a * f k) (sh g) n = _
    rw [ih, ih]; simp [prod, mul_add]

private theorem prod_comm (f g : Seq R) (n : ℕ) : prod f g n = prod g f n := by
  induction n generalizing f g with
  | zero => exact mul_comm _ _
  | succ n ih => rw [prod, prod, ih (sh f) g, ih f (sh g), add_comm]

private theorem prod_add_r (f g h : Seq R) (n : ℕ) :
    prod f (fun k => g k + h k) n = prod f g n + prod f h n := by
  rw [prod_comm, prod_add, prod_comm g f, prod_comm h f]

private theorem prod_scale_r (a : R) (f g : Seq R) (n : ℕ) :
    prod f (fun k => a * g k) n = a * prod f g n := by
  rw [prod_comm, prod_scale, prod_comm g f]

private theorem prod_assoc (f g h : Seq R) (n : ℕ) :
    prod (prod f g) h n = prod f (prod g h) n := by
  induction n generalizing f g h with
  | zero => exact mul_assoc _ _ _
  | succ n ih =>
    change prod (fun k => prod (sh f) g k + prod f (sh g) k) h n +
      prod (prod f g) (sh h) n = prod (sh f) (prod g h) n +
      prod f (fun k => prod (sh g) h k + prod g (sh h) k) n
    rw [prod_add, prod_add_r, ih, ih, ih, add_assoc]

private theorem prod_congr (n : ℕ) {f g u v : Seq R}
    (hf : ∀ i ≤ n, f i = u i) (hg : ∀ i ≤ n, g i = v i) : prod f g n = prod u v n := by
  induction n generalizing f g u v with
  | zero => simp [prod, hf, hg]
  | succ n ih =>
    simp only [prod]
    congr 1
    · apply ih <;> intro i hi
      · exact hf (i+1) (by omega)
      · exact hg i (by omega)
    · apply ih <;> intro i hi
      · exact hf i (by omega)
      · exact hg (i+1) (by omega)

def weight (f : Seq R) : Seq R := fun n => (n:R) * f n
private theorem prod_weight (f g : Seq R) (n : ℕ) :
    prod (weight f) g n + prod f (weight g) n = (n:R) * prod f g n := by
  induction n generalizing f g with
  | zero => simp [prod, weight]
  | succ n ih =>
    have sw (h : Seq R) : sh (weight h) = fun k => weight (sh h) k + sh h k := by
      funext k; simp [sh, weight, add_mul]
    simp only [prod, sw, prod_add, prod_add_r, Nat.cast_succ]
    linear_combination ih (sh f) g + ih f (sh g)

private theorem prod_eq_sum (f g : Seq R) (n : ℕ) :
    prod f g n = ∑ k ∈ range (n+1), (n.choose k : R) * f k * g (n-k) := by
  induction n generalizing f g with
  | zero => simp [prod]
  | succ n ih =>
    rw [prod, ih, ih, Finset.sum_range_succ' (n := n+1)]
    simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero,
      Nat.add_sub_add_right, Nat.choose_succ_succ, Nat.cast_add, add_mul, sum_add_distrib, sh]
    have h : (∑ k ∈ range (n+1), (n.choose (k+1) : R) * f (k+1) * g (n-k)) + f 0*g (n+1) =
        ∑ k ∈ range (n+1), (n.choose k : R) * f k * g (n-k+1) := by
      rw [sum_range_succ, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self n)]
      simp only [Nat.cast_zero, zero_mul, add_zero]
      rw [sum_range_succ']
      simp only [Nat.choose_zero_right, Nat.cast_one, Nat.sub_zero, one_mul]
      congr 1
      apply sum_congr rfl
      intro k hk
      rw [mem_range] at hk
      have e : n-(k+1)+1=n-k := by omega
      rw [e]
    linear_combination -h

/-- A derivation, with only the laws used in this proof. -/
structure Diff (R : Type*) [CommRing R] where
  d : R → R
  add : ∀ f g, d (f+g) = d f + d g
  mul : ∀ f g, d (f*g) = d f*g + f*d g
  nat : ∀ n : ℕ, d (n:R) = 0

variable (D : Diff R)
private theorem prod_diff (f g : Seq R) (n : ℕ) :
    D.d (prod f g n) = prod (fun k => D.d (f k)) g n + prod f (fun k => D.d (g k)) n := by
  induction n generalizing f g with
  | zero => exact D.mul _ _
  | succ n ih =>
    simp only [prod, D.add, ih]
    change (prod (sh (fun k => D.d (f k))) g n + prod (sh f) (fun k => D.d (g k)) n) +
      (prod (fun k => D.d (f k)) (sh g) n + prod f (sh (fun k => D.d (g k))) n) = _
    ac_rfl

structure Triple (R : Type*) where
  A : R
  B : R
  C : R

def step (a c i y : R) : R := i*a*y+c*D.d y
def row (p : Triple R) : Seq R
  | 0 => 1
  | n+1 => (n*p.A+p.B)*row p n + p.C*D.d (row p n)
def cum (p : Triple R) : Seq R
  | 0 => p.B
  | n+1 => step D p.A p.C (n+1) (cum p n)

private theorem bell (p : Triple R) (n : ℕ) :
    row D p (n+1) = prod (cum D p) (row D p) n := by
  induction n with
  | zero =>
    have h : D.d 1 = 0 := by simpa using D.nat 1
    simp [row, prod, cum, h]
  | succ n ih =>
    let f := cum D p
    let g := row D p
    have hf : sh f = fun k => (p.A * weight f k + p.A * f k) + p.C * D.d (f k) := by
      funext k; dsimp [sh, f, cum, step, weight]; ring
    have hg : sh g = fun k => (p.A * weight g k + p.B * g k) + p.C * D.d (g k) := by
      funext k; dsimp [sh, g, row, weight]; ring
    change (↑(n+1)*p.A+p.B)*row D p (n+1)+p.C*D.d (row D p (n+1)) =
      prod (sh f) g n + prod f (sh g) n
    rw [ih, hf, hg]
    simp only [prod_add, prod_add_r, prod_scale, prod_scale_r, Nat.cast_succ]
    change ((n+1:R)*p.A+p.B)*prod f g n+p.C*D.d (prod f g n) = _
    rw [prod_diff]
    linear_combination -p.A * prod_weight f g n

def delta (a : R) : Seq R
  | 0 => a
  | _+1 => 0

private theorem prod_zero (f : Seq R) (n : ℕ) : prod (fun _ => 0) f n = 0 := by
  simpa using prod_scale (0:R) f f n

private theorem prod_delta (a : R) (g : Seq R) (n : ℕ) : prod (delta a) g n = a*g n := by
  induction n generalizing g with
  | zero => rfl
  | succ n ih =>
    change prod (fun _ => 0) g n + prod (delta a) (sh g) n = _
    rw [prod_zero, ih, zero_add]; rfl

private theorem transfer (p q : Triple R) (L : R)
    (h : cum D q = fun n => delta L n + cum D p n) (n : ℕ) :
    row D q n = prod (row D p) (fun i => L^i) n := by
  let e : Seq R := fun i => L^i
  have he : sh e = fun k => L * e k := by funext k; exact pow_succ' _ _
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simp [row, prod]
    | succ n =>
      rw [bell, h, prod_add, prod_delta]
      have ht : prod (cum D p) (row D q) n = prod (cum D p) (prod (row D p) e) n :=
        prod_congr n (by intros; rfl) (fun i hi => ih i (by omega))
      rw [ht, ← prod_assoc, ih n (by omega)]
      change L*prod (row D p) e n + prod (prod (cum D p) (row D p)) e n =
        prod (sh (row D p)) e n + prod (row D p) (sh e) n
      have hb : sh (row D p) = prod (cum D p) (row D p) := funext (bell D p)
      rw [hb, he, prod_scale_r, add_comm]

def transformed (p : Triple R) (L : R) : Seq R := prod (row D p) (fun i => L^i)

private theorem transformed_bell (p : Triple R) (L : R) (n : ℕ) :
    transformed D p L (n+1) =
      prod (fun k => delta L k + cum D p k) (transformed D p L) n := by
  let e : Seq R := fun i => L^i
  have he : sh e = fun k => L * e k := by funext k; exact pow_succ' _ _
  have hb : sh (row D p) = prod (cum D p) (row D p) := funext (bell D p)
  rw [prod_add, prod_delta]
  change prod (sh (row D p)) e n + prod (row D p) (sh e) n =
    L*prod (row D p) e n + prod (cum D p) (prod (row D p) e) n
  rw [he, hb, prod_scale_r, prod_assoc, add_comm]

private theorem recover (p q : Triple R) (L : R) (N : ℕ)
    (h : ∀ i ≤ N+1, row D q i = transformed D p L i) :
    ∀ i ≤ N, cum D q i = delta L i + cum D p i := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro hi
    have e := h (i+1) (by omega)
    rw [bell, transformed_bell] at e
    have er : prod (cum D q) (row D q) i = prod (cum D q) (transformed D p L) i :=
      prod_congr i (by intros; rfl) (fun j hj => h j (by omega))
    rw [er, prod_eq_sum, prod_eq_sum, sum_range_succ, sum_range_succ] at e
    have es : (∑ j ∈ range i, (i.choose j:R) * cum D q j * transformed D p L (i-j)) =
        ∑ j ∈ range i, (i.choose j:R) * (delta L j+cum D p j) * transformed D p L (i-j) := by
      apply sum_congr rfl
      intro j hj
      rw [mem_range] at hj
      rw [ih j hj (by omega)]
    rw [es] at e
    simpa [transformed, prod, row] using add_left_cancel e

private theorem step_mul (u v k l x y : R) :
    step D u v (k+l) (x*y) = step D u v k x * y + x * step D u v l y := by
  simp only [step, D.mul]; ring

private theorem step_scale (u v k : R) (i : ℕ) (x : R) :
    step D u v k ((i:R)*x) = i * step D u v k x := by
  simp only [step, D.mul, D.nat]; ring

variable [IsDomain R] [CharZero R]

/-- Two successive homogeneous transport constraints propagate to the whole orbit. -/
private theorem propagate (a c u v : R) (r : ℕ) (hr : (r:R) ≠ 0) (f : Seq R)
    (rec : ∀ n : ℕ, f (n+1) = step D a c ((r:R)+n) (f n))
    (h₀ : step D u v r (f 0) = 0) (h₁ : step D u v ((r:R)+1) (f 1) = 0) :
    ∀ n : ℕ, step D u v ((r:R)+n) (f n) = 0 := by
  have dz : D.d 0 = 0 := by simpa using D.nat 0
  by_cases hz : f 0 = 0
  · have hf (n : ℕ) : f n = 0 := by
      induction n with
      | zero => exact hz
      | succ n ih => simp [rec n, ih, step, dz]
    intro n; simp [hf, step, dz]
  by_cases hv : v = 0
  · subst v
    have hu : u = 0 := by
      simp only [step, zero_mul, add_zero, mul_eq_zero, hr, hz, false_or, or_false] at h₀
      exact h₀
    intro n; simp [step, hu]
  have g : f 1 = step D a c r (f 0) := by simpa using rec 0
  intro n
  induction n with
  | zero => simpa using h₀
  | succ n ih =>
    let m : R := r+n
    have w : (r:R)*f 0*D.d (f n) - m*D.d (f 0)*f n = 0 := by
      apply (mul_eq_zero.mp (show v * _ = 0 from ?_)).resolve_left hv
      dsimp [step] at h₀ ih
      dsimp [m]
      linear_combination (r:R) * f 0 * ih - ((r:R)+n) * f n * h₀
    have rel : (r:R)*(f 0*f (n+1)) = (r+n : R)*(f 1*f n) := by
      rw [rec, g]; dsimp [step, m] at *
      linear_combination c*w
    have e := congrArg (step D u v ((r:R)+(m+1))) rel
    rw [step_scale, show (r+n:R) = ((r+n:ℕ):R) by simp, step_scale] at e
    rw [step_mul, show (r:R)+(m+1) = ((r:R)+1)+m by ring, step_mul] at e
    change step D u v m (f n) = 0 at ih
    rw [h₀, ih, h₁] at e
    simp only [zero_mul, mul_zero, zero_add, add_zero] at e
    have et := (mul_eq_zero.mp ((mul_eq_zero.mp e).resolve_left hr)).resolve_left hz
    simpa [m, Nat.cast_succ, add_assoc] using et

private theorem cum_ext_from (p q : Triple R) (j : ℕ)
    (he : cum D q j = cum D p j)
    (h₁ : cum D q (j+1) = cum D p (j+1))
    (h₂ : cum D q (j+2) = cum D p (j+2)) :
    ∀ n, cum D q (j+n) = cum D p (j+n) := by
  let u := q.A-p.A
  let v := q.C-p.C
  let f : Seq R := fun n => cum D p (j+n)
  have rec (n : ℕ) : f (n+1) = step D p.A p.C (((j+1:ℕ):R)+n) (f n) := by
    dsimp [f]; rw [← Nat.add_assoc, cum]; simp only [Nat.cast_add, Nat.cast_one]
    congr 1; ring
  have dif (k : R) (y : R) :
      step D u v k y = step D q.A q.C k y - step D p.A p.C k y := by
    dsimp [step,u,v]; ring
  have z₀ : step D u v ((j+1:ℕ):R) (f 0) = 0 := by
    rw [dif]; dsimp [f]; rw [Nat.add_zero, ← he]
    have b := h₁
    rw [cum, cum, ← he] at b
    simpa using sub_eq_zero.mpr b
  have z₁ : step D u v (((j+1:ℕ):R)+1) (f 1) = 0 := by
    rw [dif]; dsimp [f]; rw [← h₁]
    have b := h₂
    change step D q.A q.C (↑(j+1)+1) (cum D q (j+1)) =
      step D p.A p.C (↑(j+1)+1) (cum D p (j+1)) at b
    rw [← h₁] at b
    exact sub_eq_zero.mpr b
  have allz := propagate D p.A p.C u v (j+1) (by exact_mod_cast Nat.succ_ne_zero j) f rec z₀ z₁
  intro n
  induction n with
  | zero => simpa using he
  | succ n ih =>
    rw [← Nat.add_assoc, cum, cum, ih]
    have z := allz n
    rw [dif, sub_eq_zero] at z
    dsimp [f] at z
    convert z using 2 <;> push_cast <;> ring

private theorem four_cumulants (p q : Triple R) (L : R)
    (h₀ : q.B = L+p.B) (h₁ : cum D q 1 = cum D p 1)
    (h₂ : cum D q 2 = cum D p 2) (h₃ : cum D q 3 = cum D p 3) :
    ∀ n, row D q n = transformed D p L n := by
  apply transfer
  funext n
  cases n with
  | zero => exact h₀
  | succ n =>
    have allc := cum_ext_from D p q 1 h₁ h₂ h₃ n
    simpa [delta, Nat.one_add] using allc

/-- Finite determination includes all singular parameter strata. -/
theorem four_rows (p q : Triple R) (L : R) :
    (∀ n, row D q n = transformed D p L n) ↔
    ∀ n ≤ 4, row D q n = transformed D p L n := by
  refine ⟨fun h n _ => h n, fun h => ?_⟩
  have e := recover D p q L 3 h
  exact four_cumulants D p q L (e 0 (by decide)) (by simpa [delta] using e 1 (by decide))
    (by simpa [delta] using e 2 (by decide)) (by simpa [delta] using e 3 (by decide))

/-- Three affine-linear equations in the unknown target transport coefficients. -/
theorem linear_criterion (p q : Triple R) (L : R) :
    (∀ n, row D q n = transformed D p L n) ↔
    q.B = L+p.B ∧
    step D q.A q.C 1 (L+p.B) = cum D p 1 ∧
    step D q.A q.C 2 (cum D p 1) = cum D p 2 ∧
    step D q.A q.C 3 (cum D p 2) = cum D p 3 := by
  have s₁ : cum D q 1 = step D q.A q.C 1 q.B := by simp [cum]
  have s₂ : cum D q 2 = step D q.A q.C 2 (cum D q 1) := by
    change step D q.A q.C ((1:ℕ)+1 : R) _ = _; norm_num
  have s₃ : cum D q 3 = step D q.A q.C 3 (cum D q 2) := by
    change step D q.A q.C ((2:ℕ)+1 : R) _ = _; norm_num
  constructor
  · intro h
    have e := recover D p q L 3 (fun i _ => h i)
    have h₀ : q.B=L+p.B := e 0 (by decide)
    have h₁ : cum D q 1 = cum D p 1 := by simpa [delta] using e 1 (by decide)
    have h₂ : cum D q 2 = cum D p 2 := by simpa [delta] using e 2 (by decide)
    have h₃ : cum D q 3 = cum D p 3 := by simpa [delta] using e 3 (by decide)
    refine ⟨h₀, ?_, ?_, ?_⟩
    · rw [← h₀, ← s₁]; exact h₁
    · rw [← h₁, ← s₂]; exact h₂
    · rw [← h₂, ← s₃]; exact h₃
  · rintro ⟨h₀,h₁,h₂,h₃⟩
    rw [← h₀, ← s₁] at h₁
    have e₁ : cum D q 1 = cum D p 1 := h₁
    rw [← e₁, ← s₂] at h₂
    have e₂ : cum D q 2 = cum D p 2 := h₂
    rw [← e₂, ← s₃] at h₃
    exact four_cumulants D p q L h₀ e₁ e₂ h₃

omit [IsDomain R] [CharZero R] in
private theorem transformed_zero (p : Triple R) (n : ℕ) : transformed D p 0 n = row D p n := by
  have e : (fun i : ℕ => (0:R)^i) = delta 1 := by
    funext i; cases i <;> simp [delta]
  rw [transformed, e, prod_comm, prod_delta, one_mul]

/-- With no left binomial factor the optimal cutoff drops to three. -/
theorem three_rows (p q : Triple R) : (∀ n, row D q n = row D p n) ↔
    ∀ n ≤ 3, row D q n = row D p n := by
  refine ⟨fun h n _ => h n, fun h => ?_⟩
  have e := recover D p q 0 2 (fun i hi => (h i hi).trans (transformed_zero D p i).symm)
  have h₀ : cum D q 0 = cum D p 0 := by simpa [delta] using e 0 (by decide)
  have h₁ : cum D q 1 = cum D p 1 := by simpa [delta] using e 1 (by decide)
  have h₂ : cum D q 2 = cum D p 2 := by simpa [delta] using e 2 (by decide)
  have eqc := cum_ext_from D p q 0 h₀ h₁ h₂
  intro n
  rw [← transformed_zero D p n]
  apply transfer
  funext i
  have z : delta (0:R) i = 0 := by cases i <;> rfl
  simpa [z] using eqc i


/-- The pure-shift fiber is the kernel of a two-by-two polynomial matrix
intersected with the permitted affine and quadratic coefficient shapes. -/
theorem pure_locus (p q : Triple R) :
    (∀ n, row D q n = row D p n) ↔
    q.B = p.B ∧ step D (q.A-p.A) (q.C-p.C) 1 p.B = 0 ∧
      step D (q.A-p.A) (q.C-p.C) 2 (cum D p 1) = 0 := by
  have s₁ (t : Triple R) : cum D t 1 = step D t.A t.C 1 t.B := by simp [cum]
  have s₂ (t : Triple R) : cum D t 2 = step D t.A t.C 2 (cum D t 1) := by
    change step D t.A t.C ((1:ℕ)+1 : R) _ = _; norm_num
  have df (k y : R) : step D (q.A-p.A) (q.C-p.C) k y =
      step D q.A q.C k y - step D p.A p.C k y := by unfold step; ring
  simp only [df, sub_eq_zero]
  constructor
  · intro h
    have e := recover D p q 0 2 (fun i _ => (h i).trans (transformed_zero D p i).symm)
    have e₀ : q.B = p.B := by simpa [delta, cum] using e 0 (by decide)
    have e₁ : cum D q 1 = cum D p 1 := by simpa [delta] using e 1 (by decide)
    have e₂ : cum D q 2 = cum D p 2 := by simpa [delta] using e 2 (by decide)
    refine ⟨e₀, ?_, ?_⟩
    · simpa only [s₁, e₀] using e₁
    · simpa only [s₂, e₁] using e₂
  · rintro ⟨e₀,h₁,h₂⟩
    have e₁ : cum D q 1 = cum D p 1 := by simpa only [s₁, e₀] using h₁
    have e₂ : cum D q 2 = cum D p 2 := by simpa only [s₂, e₁] using h₂
    have eqc := cum_ext_from D p q 0 e₀ e₁ e₂
    intro n
    rw [← transformed_zero D p n]
    apply transfer
    funext i
    have z : delta (0:R) i = 0 := by cases i <;> rfl
    simpa [z] using eqc i

section PolynomialRows
variable {K : Type*} [Field K]
noncomputable def polyDiff : Diff K[X] where
  d := derivative
  add := map_add _
  mul := fun _ _ => derivative_mul
  nat := fun _ => derivative_natCast

/-- Parameters in the order (α, β, γ; α', β', γ') of the published problem. -/
structure Params (K : Type*) where
  a : K
  b : K
  g : K
  a' : K
  b' : K
  g' : K

noncomputable def coeffs (p : Params K) : Triple K[X] where
  A := C p.a + C p.a' * X
  B := C (p.a+p.g) + C (p.a'+p.b'+p.g') * X
  C := C p.b * X + C p.b' * X^2

noncomputable def P (p : Params K) (n : ℕ) : K[X] := row polyDiff (coeffs p) n

noncomputable def translated (t : K) (p : Triple K[X]) : Triple K[X] :=
  ⟨p.A.comp (X+C t), p.B.comp (X+C t), p.C.comp (X+C t)⟩

private theorem translated_row (t : K) (p : Triple K[X]) (n : ℕ) :
    row polyDiff (translated t p) n = (row polyDiff p n).comp (X+C t) := by
  induction n with
  | zero => simp [row]
  | succ n ih =>
    rw [row, row, ih]
    simp [translated, polyDiff, derivative_comp]

/-- Equation (6.10) as an explicit finite sum of row polynomials. -/
def IdentityAt (p q : Params K) (z₀ z₁ z₂ : K) (n : ℕ) : Prop :=
  P q n = ∑ k ∈ range (n+1), (n.choose k : K[X]) *
    (P p k).comp (X+C z₂) * (C z₀+C z₁*X)^(n-k)

private theorem bridge (p q : Params K) (z₀ z₁ z₂ : K) (n : ℕ) :
    IdentityAt p q z₀ z₁ z₂ n ↔
    row polyDiff (coeffs q) n =
      transformed polyDiff (translated z₂ (coeffs p)) (C z₀+C z₁*X) n := by
  simp only [IdentityAt, transformed, prod_eq_sum, translated_row, P]

section Classification
variable [CharZero K]

/-- Salas--Sokal Problems 6.3 and 6.5, with all complex specializations allowed. -/
theorem problem_6_5 (p q : Params K) (z₀ z₁ z₂ : K) :
    (∀ n, IdentityAt p q z₀ z₁ z₂ n) ↔ ∀ n ≤ 4, IdentityAt p q z₀ z₁ z₂ n := by
  simp only [bridge]; exact four_rows _ _ _ _

/-- The full parameter locus in (6.10), written as finite linear constraints for q. -/
theorem parameter_locus (p q : Params K) (z₀ z₁ z₂ : K) :
    let s := translated z₂ (coeffs p)
    let u := coeffs q
    let L : K[X] := C z₀+C z₁*X
    (∀ n, IdentityAt p q z₀ z₁ z₂ n) ↔
      u.B = L+s.B ∧
      step polyDiff u.A u.C 1 (L+s.B) = cum polyDiff s 1 ∧
      step polyDiff u.A u.C 2 (cum polyDiff s 1) = cum polyDiff s 2 ∧
      step polyDiff u.A u.C 3 (cum polyDiff s 2) = cum polyDiff s 3 := by
  dsimp only
  simp only [bridge]
  exact linear_criterion _ _ _ _

/-- Salas--Sokal Problem 6.4, including lower-dimensional parameter loci. -/
theorem problem_6_4 (p q : Params K) (t : K) :
    (∀ n, P q n = (P p n).comp (X+C t)) ↔
    ∀ n ≤ 3, P q n = (P p n).comp (X+C t) := by
  simp only [P, ← translated_row]
  exact three_rows _ _ _

end Classification

/-- The coefficients of the implemented rows obey the original two-term triangle. -/
private theorem euler_coeff (y : K[X]) (k : ℕ) :
    (X * derivative y).coeff k = (k:K) * y.coeff k := by
  cases k with
  | zero => simp
  | succ k => rw [coeff_X_mul, coeff_derivative, Nat.cast_succ, mul_comm]

private theorem expand_row (p : Params K) (n : ℕ) :
    let y := P p n
    let e := X * derivative y
    P p (n+1) = (C (n*p.a+p.a+p.g)*y + C p.b*e) +
      X*(C (n*p.a'+p.a'+p.b'+p.g')*y + C p.b'*e) := by
  dsimp only
  change ((n:K[X])*(coeffs p).A+(coeffs p).B)*P p n +
    (coeffs p).C*derivative (P p n) = _
  simp only [coeffs, map_add, map_mul, map_natCast]
  ring

theorem boundary_coeff (p : Params K) (n : ℕ) :
    (P p (n+1)).coeff 0 = (p.a*(n+1)+p.g)*(P p n).coeff 0 := by
  rw [expand_row]
  simp only [coeff_add, coeff_X_mul_zero, coeff_C_mul, euler_coeff, Nat.cast_zero]
  ring

theorem triangle_coeff (p : Params K) (n k : ℕ) :
    (P p (n+1)).coeff (k+1) =
      (p.a*(n+1)+p.b*(k+1)+p.g)*(P p n).coeff (k+1) +
      (p.a'*(n+1)+p.b'*(k+1)+p.g')*(P p n).coeff k := by
  rw [expand_row]
  simp only [coeff_add, coeff_X_mul, coeff_C_mul, euler_coeff, coeff_derivative, Nat.cast_succ]
  ring

theorem initial_row (p : Params K) : P p 0 = 1 := rfl

private def source4 : Params K := ⟨0,1,0,0,0,1⟩
private def target4 : Params K := ⟨0,1,1,1,-2,1⟩
private def source3 : Params K := ⟨0,-1,0,0,1,0⟩
private def target3 : Params K := ⟨0,0,1,1,0,0⟩

private noncomputable def gap4 (n : ℕ) : K[X] :=
  P target4 n - transformed polyDiff (coeffs source4) (1-X) n
private noncomputable def gap3 (n : ℕ) : K[X] :=
  P target3 n - (P source3 n).comp (X+1)

set_option maxHeartbeats 2000000 in
/-- A genuine affine binomial transform passes rows 1--3 and fails row 4 by X². -/
theorem sharp_four : (∀ n ≤ 3, gap4 (K := K) n = 0) ∧ gap4 (K := K) 4 = X^2 := by
  have hc : Polynomial.C (2:K) = (2:K[X]) := by exact map_ofNat _ _
  constructor
  · intro n hn
    have h : n=0 ∨ n=1 ∨ n=2 ∨ n=3 := by omega
    rcases h with rfl|rfl|rfl|rfl
    all_goals norm_num [gap4, P, transformed, prod, sh, row, polyDiff, coeffs, source4, target4,
      derivative_mul, derivative_sub, derivative_X_sq, hc] <;> ring
  · norm_num [gap4, P, transformed, prod, sh, row, polyDiff, coeffs, source4, target4,
      derivative_mul, derivative_sub, derivative_X_sq, hc]; ring

/-- The nonzero shift x ↦ x+1 passes rows 1--2 and fails row 3 by -X(X+1). -/
theorem sharp_three : (∀ n ≤ 2, gap3 (K := K) n = 0) ∧ gap3 (K := K) 3 = -X*(X+1) := by
  have hc : Polynomial.C (2:K) = (2:K[X]) := by exact map_ofNat _ _
  constructor
  · intro n hn
    have h : n=0 ∨ n=1 ∨ n=2 := by omega
    rcases h with rfl|rfl|rfl
    all_goals norm_num [gap3, P, row, polyDiff, coeffs, source3, target3,
      derivative_mul, derivative_sub, derivative_X_sq, hc] <;> ring
  · norm_num [gap3, P, row, polyDiff, coeffs, source3, target3,
      derivative_mul, derivative_sub, derivative_X_sq, hc]; ring

/-- Sharpness in the exact sum notation, already for z₂=0. -/
theorem four_is_optimal :
    ∃ p q : Params K, (∀ n ≤ 3, IdentityAt p q 1 (-1) 0 n) ∧ ¬IdentityAt p q 1 (-1) 0 4 := by
  have h (n : ℕ) : IdentityAt (source4 : Params K) target4 1 (-1) 0 n ↔ gap4 (K := K) n = 0 := by
    rw [bridge, gap4, sub_eq_zero]
    have hh : translated (0:K) (coeffs source4) = coeffs source4 := by
      simp [translated]
    rw [hh]
    simp [P, sub_eq_add_neg]
  refine ⟨source4, target4, ?_, ?_⟩
  · exact fun n hn => (h n).2 (sharp_four.1 n hn)
  · rw [h, sharp_four.2]
    exact pow_ne_zero _ X_ne_zero

/-- Sharpness of the three-row statement even for a nonzero pure shift. -/
theorem three_is_optimal :
    ∃ p q : Params K, (∀ n ≤ 2, P q n = (P p n).comp (X+1)) ∧
      P q 3 ≠ (P p 3).comp (X+1) := by
  refine ⟨source3, target3, fun n hn => sub_eq_zero.mp (sharp_three.1 n hn), ?_⟩
  intro eq
  have h : gap3 (K := K) 3 = 0 := sub_eq_zero.mpr eq
  rw [sharp_three.2] at h
  have e : (X+1:K[X]) ≠ 0 := by
    intro z
    have ez := congrArg (eval (0:K)) z
    simp at ez
  exact (mul_ne_zero (neg_ne_zero.mpr X_ne_zero) e) h

end PolynomialRows
end GKP

#print axioms GKP.triangle_coeff
#print axioms GKP.boundary_coeff
#print axioms GKP.problem_6_5
#print axioms GKP.parameter_locus
#print axioms GKP.pure_locus
#print axioms GKP.problem_6_4
#print axioms GKP.four_is_optimal
#print axioms GKP.three_is_optimal

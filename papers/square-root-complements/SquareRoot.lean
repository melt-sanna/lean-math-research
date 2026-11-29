import DyadicSchedule
import SumRepresentation
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Sqrt
open Finset Real Nibble
open scoped Pointwise
namespace ExactSum

private theorem growth (k : ℕ) (hk : 64 ≤ k) : 2^40*k ≤ (2:ℕ)^k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k hk ih => rw [pow_succ]; omega

/-- A square-root sized set of forbidden sums with bounded nonzero difference
multiplicities has an exact self-sum complement. All constants are explicit. -/
theorem square_root {G : Type*} [Fintype G] [AddCommGroup G] [DecidableEq G]
    (T : Finset G) (inj : Function.Injective (fun x : G => x+x))
    (n : ℕ) (order : Fintype.card G = n) (largeN : 65536^64 ≤ n)
    (size : 2^144*T.card^2 ≤ n) (C : ℕ) (cap : C^4 ≤ n)
    (corr : ∀ h : G, h ≠ 0 → (T.filter (fun x => x+h ∈ T)).card ≤ C) :
    ∃ A : Finset G, A+A = Tᶜ := by
  have nz : n ≠ 0 := by intro hn; rw [hn] at largeN; norm_num at largeN
  let k := Nat.log 65536 n
  have hk : 64 ≤ k := (Nat.le_log_iff_pow_le (by norm_num) nz).mpr largeN
  have k1 : 1 ≤ k := by omega
  let q := (2:ℝ)^k
  let d := q^8/2^64
  have q1 : 1 ≤ q := one_le_pow₀ (by norm_num)
  have qp : 0 < q := zero_lt_one.trans_le q1
  have dp : 0 < d := by dsimp [d]; positivity
  have np : (0:ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero nz
  have klo : (65536:ℝ)^k ≤ n := by exact_mod_cast Nat.pow_log_le_self 65536 nz
  have khi : (n:ℝ) < 65536^(k+1) := by
    exact_mod_cast Nat.lt_pow_succ_log_self (b := 65536) (by norm_num) n
  have q16 : q^16 = (65536:ℝ)^k := by
    dsimp [q]; rw [←pow_mul, Nat.mul_comm, pow_mul]; norm_num
  have lo : q^16 ≤ n := by rw [q16]; exact klo
  have up : (n:ℝ) ≤ 65536*q^16 := by rw [q16]; rw [pow_succ] at khi; linarith
  have t2 : (2:ℝ)^144*(T.card:ℝ)^2 ≤ n := by exact_mod_cast size
  have tbound : (T.card:ℝ) ≤ d := by
    apply le_of_pow_le_pow_left₀ (n := 2) (by norm_num) dp.le
    dsimp only [d]; nlinarith only [t2,up]
  have c4 : (C:ℝ)^4 ≤ n := by exact_mod_cast cap
  have cB : (C:ℝ) ≤ 16*q^4 := by
    apply le_of_pow_le_pow_left₀ (n := 4) (by norm_num) (by positivity)
    nlinarith only [c4,up]
  have kgrow : (2:ℝ)^40*k ≤ q := by dsimp only [q]; exact_mod_cast growth k hk
  have Dmin : 2^50*(k:ℝ)^3*(C+1) ≤ scale d k := by
    have h₁ := pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ 2^40*k) kgrow 3
    have q4 := one_le_pow₀ q1 (n := 4)
    have h₂ : (C:ℝ)+1 ≤ 17*q^4 := by linarith
    have h₃ := mul_le_mul h₁ h₂ (by positivity : (0:ℝ) ≤ C+1) (pow_nonneg qp.le 3)
    change _ ≤ q^8/2^64/q
    apply (le_div_iff₀ qp).mpr
    have h₄ := mul_le_mul_of_nonneg_right h₃ qp.le
    nlinarith only [h₄,show 0 ≤ q^8 by positivity]
  have power40 : ((2:ℝ)^40)^k = q^40 := by dsimp [q]; rw [←pow_mul,←pow_mul,Nat.mul_comm]
  have top : 65536*q^16 < q^40 := by
    change 65536*((2:ℝ)^k)^16 < ((2:ℝ)^k)^40
    rw [←pow_mul,←pow_mul,show (65536:ℝ) = 2^16 by norm_num,←pow_add]
    exact pow_lt_pow_right₀ (by norm_num) (by omega)
  have finish : requests n k < 1 := by
    unfold requests; rw [power40]
    exact (div_lt_one (by positivity)).mpr (up.trans_lt top)
  have tail : (2*(n:ℝ))*exp (-(64*(k:ℝ))) ≤ 1/2 := by
    have pow64 : 4*(n:ℝ) ≤ (2:ℝ)^(64*k) := by
      apply le_trans (mul_le_mul_of_nonneg_left up (by norm_num))
      change 4*(65536*((2:ℝ)^k)^16) ≤ _
      rw [←pow_mul,←mul_assoc,show (4:ℝ)*65536=2^18 by norm_num,←pow_add]
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    have expBound : (2:ℝ)^(64*k) ≤ exp (64*(k:ℝ)) := by
      have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2)
        (show (2:ℝ) ≤ exp 1 by linarith [Real.add_one_le_exp (1:ℝ)]) (64*k)
      rw [←Real.exp_nat_mul, mul_one] at h
      simpa using h
    rw [exp_neg,←div_eq_mul_inv,div_le_iff₀ (exp_pos _)]
    linarith [pow64.trans expBound]
  apply of_schedule T inj C corr k (degrees d k) (reserves d k) (requests n)
    (fun i => 1/(8*degrees d k i)) (fun _ => 64*k)
    (fun i => degrees d k i/(16*k)) (fun _ => 1/(8*k))
  · rw [order]; exact schedule C k d n k1 dp np Dmin tail
  · exact finish
  · simpa [degrees,scale] using tbound
  · rw [order]
    simp only [reserves,scale,pow_zero,div_one,Nat.cast_zero,zero_div,sub_zero]
    have eight : q^8 ≤ q^16 := pow_le_pow_right₀ q1 (by norm_num)
    have two : 2 ≤ q^16 := by
      change 2 ≤ ((2:ℝ)^k)^16
      rw [←pow_mul]
      simpa using (pow_le_pow_right₀ (a := (2:ℝ)) (by norm_num) (show 1 ≤ k*16 by omega))
    dsimp only [d] at tbound ⊢
    nlinarith only [eight,two,lo,tbound]
  · simp [requests,order]

#print axioms square_root

/-- Direct cyclic-group formulation with a bound for each nonzero shift. -/
theorem cyclic (n : ℕ) [NeZero n] (odd : Odd n) (largeN : 65536^64 ≤ n)
    (T : Finset (ZMod n)) (size : 2^144*T.card^2 ≤ n)
    (overlap : ∀ h : ZMod n, h ≠ 0 → (T.filter (fun x => x+h ∈ T)).card^4 ≤ n) :
    ∃ A : Finset (ZMod n), A+A = Tᶜ := by
  have unit : IsUnit (2 : ZMod n) := (ZMod.isUnit_iff_coprime 2 n).mpr odd.coprime_two_left
  have inj : Function.Injective (fun x : ZMod n => x+x) := by
    intro x y h
    apply unit.mul_right_injective
    simpa only [two_mul] using h
  let C := Nat.sqrt (Nat.sqrt n)
  have cap : C^4 ≤ n := by
    rw [show C^4 = (C^2)^2 by ring]
    exact (Nat.pow_le_pow_left (Nat.sqrt_le' (Nat.sqrt n)) 2).trans (Nat.sqrt_le' n)
  apply square_root T inj n (ZMod.card n) largeN size C cap
  intro h hn
  apply Nat.le_sqrt'.mpr
  apply Nat.le_sqrt'.mpr
  simpa only [←pow_mul] using overlap h hn

#print axioms cyclic
end ExactSum

import PrimeWindow
import Mathlib.Algebra.BigOperators.Intervals
open Finset
namespace EgyptianWindow

/-- Each of three successive ratio-4/3 intervals carries harmonic mass < 1/3. -/
private theorem third (b : ℕ) :
    (∑ n ∈ Ioc b (4*b/3), (n:ℚ)⁻¹) < 1/3 := by
  have hp : (0:ℚ) < (b:ℚ)+1 := by positivity
  have le := sum_le_sum (s := Ioc b (4*b/3)) (fun n hn => inv_anti₀ hp
    (show (b:ℚ)+1 ≤ n by exact_mod_cast (mem_Ioc.mp hn).1))
  simp only [sum_const,nsmul_eq_mul,Nat.card_Ioc] at le
  apply le.trans_lt
  rw [←div_eq_mul_inv,div_lt_div_iff₀ hp (by norm_num)]
  have h : 3*(4*b/3-b) < b+1 := by omega
  exact_mod_cast (by simpa [mul_comm] using h : (4*b/3-b)*3 < 1*(b+1))

theorem good_wide_interval {b p q K M : ℕ} (hp : p.Prime) (hq : q.Prime)
    (Kpos : 1 ≤ K) (lp : K*K.factorial < p) (lq : K*K.factorial < q)
    (bounds : 3*b ≤ K*p ∧ 3*b ≤ K*q) (hb : p ∣ b) (hb' : q ∣ b+1)
    (lower : b+2 ≤ M) (upper : 10*M ≤ 23*b) (size : 200 ≤ b) : Good M := by
  intro S hM lim total
  have f := free_of_bound hp Kpos lp (show M ≤ K*p by omega) lim total
  have g := free_of_bound hq Kpos lq (show M ≤ K*q by omega) lim total
  apply gap_of_hole hM lower (fun h => f _ h hb) (fun h => g _ h hb')
  by_contra! no
  let c := 4*b/3
  let e := 4*c/3
  let u := 4*e/3
  have cap : M ≤ u := by dsimp [u,e,c]; omega
  have sub : S ⊆ Ioc b u := fun n hn => mem_Ioc.mpr ⟨no n hn,(lim n hn).2.trans cap⟩
  have mass := sum_le_sum_of_subset_of_nonneg (f := fun n : ℕ => (n:ℚ)⁻¹)
    sub (fun n _ _ => inv_nonneg.mpr (Nat.cast_nonneg n))
  have bc : b≤c := by dsimp [c]; omega
  have ce : c≤e := by dsimp [e]; omega
  have eu : e≤u := by dsimp [u]; omega
  rw [total,←sum_Ioc_consecutive _ (bc.trans ce) eu,←sum_Ioc_consecutive _ bc ce] at mass
  linarith only [mass,third b,third c,third e]

#print axioms good_wide_interval
end EgyptianWindow

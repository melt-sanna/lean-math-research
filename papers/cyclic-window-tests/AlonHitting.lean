import AlonCounting
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

open Finset Real
namespace AlonHitting

private theorem miss_bound (n d m : ℕ) (hn : 0 < n) (hd : d ≤ n)
    (q : ℝ) (hm : q*n ≤ m) :
    ((n-d:ℕ):ℝ)^m ≤ (n:ℝ)^m * exp (-q*d) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hd' : (d:ℝ) ≤ n := by exact_mod_cast hd
  have hbase : 1-(d:ℝ)/n ≤ exp (-(d:ℝ)/n) := by
    have H := Real.add_one_le_exp (-(d:ℝ)/n)
    simpa only [neg_div,sub_eq_add_neg,add_comm] using H
  have h0 : 0 ≤ 1-(d:ℝ)/n := sub_nonneg.mpr ((div_le_one hn').mpr hd')
  have hde : -(m:ℝ)*d/n ≤ -q*d := by
    apply (div_le_iff₀ hn').mpr
    nlinarith [mul_le_mul_of_nonneg_right hm (show (0:ℝ) ≤ d by positivity)]
  calc
    _ = ((n:ℝ)*(1-(d:ℝ)/n))^m := by rw [Nat.cast_sub hd]; congr 1; field_simp
    _ = (n:ℝ)^m*(1-(d:ℝ)/n)^m := mul_pow .. 
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 hbase m) (by positivity)
    _ ≤ _ := by
      rw [←Real.exp_nat_mul]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply exp_le_exp.mpr
      convert hde using 1
      ring

/-- Hit simultaneously all large entries in several finite families. Each
family has a description length in a common alphabet of size b. -/
theorem hit_families {G ι : Type*} [Fintype G] [Nonempty G] [DecidableEq G]
    (J : Finset ι) (fam : ι → Finset (Finset G)) (len : ι → ℕ) {b m : ℕ}
    (hb : 1 < b) (hJ : J.card < b^2)
    (counts : ∀ i ∈ J, (fam i).card ≤ b^(len i))
    (q : ℝ) (hm : q*Fintype.card G ≤ m) :
    ∃ F : Finset G, F.card ≤ m ∧ ∀ i ∈ J, ∀ D ∈ fam i, Disjoint F D →
      q*D.card ≤ ((len i:ℝ)+2)*log b := by
  classical
  let n := Fintype.card G
  let big (i : ι) := (fam i).filter (fun D => ((len i:ℝ)+2)*log b < q*D.card)
  let idx := J.sigma big
  have hn : 0 < n := Fintype.card_pos
  have hb' : (0:ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have each (i : ι) (D : Finset G) (hD : D ∈ big i) :
      ((n-D.card:ℕ):ℝ)^m ≤ (n:ℝ)^m / (b:ℝ)^(len i+2) := by
    have hh := (mem_filter.mp hD).2
    have H := miss_bound n D.card m hn (card_le_univ D) q hm
    calc
      _ ≤ _ := H
      _ ≤ (n:ℝ)^m*exp (-(((len i:ℝ)+2)*log b)) :=
        mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith)) (by positivity)
      _ = _ := by
        rw [exp_neg,show ((len i:ℝ)+2) = ((len i+2:ℕ):ℝ) by norm_num,exp_nat_mul,exp_log hb',div_eq_mul_inv]
  have level (i : ι) (hi : i ∈ J) :
      (∑ D ∈ big i, ((n-D.card:ℕ):ℝ)^m) ≤ (n:ℝ)^m / (b:ℝ)^2 := by
    have H := sum_le_sum (s := big i) (each i)
    have hc : (((big i).card):ℝ) ≤ (b:ℝ)^(len i) := by
      exact_mod_cast (card_filter_le ..).trans (counts i hi)
    simp only [sum_const,nsmul_eq_mul] at H
    calc
      _ ≤ _ := H
      _ ≤ _ := mul_le_mul_of_nonneg_right hc (by positivity)
      _ = _ := by rw [pow_add]; field_simp
  have H : (∑ z ∈ idx, ((n-z.2.card:ℕ):ℝ)^m) < (n:ℝ)^m := by
    rw [show idx = J.sigma big from rfl, sum_sigma]
    calc
      _ ≤ _ := sum_le_sum level
      _ = (J.card:ℝ)*((n:ℝ)^m / (b:ℝ)^2) := by simp
      _ < (b:ℝ)^2*((n:ℝ)^m / (b:ℝ)^2) := mul_lt_mul_of_pos_right (by exact_mod_cast hJ) (by positivity)
      _ = _ := by field_simp
  obtain ⟨F,hF,hall⟩ := AlonCounting.exists_hitting (G := G) idx (fun z => z.2) m (by exact_mod_cast H)
  refine ⟨F,hF,fun i hi D hD hd => ?_⟩
  by_contra! h
  exact hall ⟨i,D⟩ (mem_sigma.mpr ⟨hi,mem_filter.mpr ⟨hD,h⟩⟩) hd

#print axioms hit_families
end AlonHitting

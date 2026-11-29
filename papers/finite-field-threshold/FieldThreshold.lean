import DoubledTutte
import Results.TutteThreshold.Solution.Main
import Mathlib.Algebra.Field.ZMod
import Mathlib.Analysis.SpecificLimits.Normed

open Finset Matroid Filter
open scoped Topology
open AxisThreshold Results.TutteThreshold
namespace FieldThreshold
noncomputable section
open scoped Classical
variable (F : Type*) [Field F] [Fintype F]

/-- One matrix for every size, valid simultaneously for all evaluation parameters. -/
theorem field_envelope (n : ℕ) (hn : 0 < n) :
    ∃ (r : ℕ) (v : Fin n → Vec F r), IsAdmissible (doubled F v) ∧
      ∀ x : ℝ, 1 < x → rho (doubled F v) x ≤
        ((n:ℝ)+1)^4 * (x^3/(9*(x-1)))^n := by
  obtain ⟨r,v,hr,hv,hb,hcount⟩ := dense_columns F n hn
  refine ⟨r,v,double_admissible F v hv,?_⟩
  intro x hx
  have ht : 0 < x-1 := sub_pos.mpr hx
  have hxp : 0 < x := by linarith
  let b := tutte (doubled F v) 1 1
  have hc : (3:ℝ)^n ≤ ((n:ℝ)+1)^2*(2^r*(selections F v).card) := by exact_mod_cast hcount
  have hmass : ((2:ℝ)^r*(selections F v).card) ≤ b := by exact_mod_cast mass_lower F v hb
  have hbpos : 0 < b := by
    have hcpos : 0 < ((selections F v).card : ℝ) := by exact_mod_cast card_pos.mpr hb
    exact lt_of_lt_of_le (mul_pos (by positivity) hcpos) hmass
  have hbnd : (3:ℝ)^n ≤ ((n:ℝ)+1)^2*b :=
    hc.trans (mul_le_mul_of_nonneg_left hmass (by positivity))
  have h9 : (9:ℝ)^n ≤ ((n:ℝ)+1)^4*b^2 := calc
    _ = ((3:ℝ)^n)^2 := by rw [←pow_mul,Nat.mul_comm,pow_mul]; norm_num
    _ ≤ (((n:ℝ)+1)^2*b)^2 := by gcongr
    _ = _ := by ring
  apply (div_le_iff₀ (pow_pos hbpos 2)).mpr
  calc
    _ ≤ (x^3/(x-1))^n := combined_axes_bound F v hb hr hx
    _ = (x^3/(9*(x-1)))^n*(9:ℝ)^n := by rw [←mul_pow]; congr 1; field_simp
    _ ≤ (x^3/(9*(x-1)))^n*(((n:ℝ)+1)^4*b^2) := mul_le_mul_of_nonneg_left h9 (by positivity)
    _ = _ := by ring

private theorem choose_size {a K : ℝ} (ha : 0 < a) (ha9 : a < 9) (hK : 0 < K) (N : ℕ) :
    ∃ n : ℕ, N < n ∧ K*((n:ℝ)+1)^4 * a^n < (9:ℝ)^n := by
  have hR : 1 < 9/a := (one_lt_div ha).mpr ha9
  have ht := tendsto_pow_const_div_const_pow_of_one_lt 4 hR
  have he := ht.eventually (gt_mem_nhds (show 0 < 1/(16*K) by positivity))
  obtain ⟨n,hn,hs⟩ := ((eventually_gt_atTop N).and he).exists
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hrpos : 0 < (9/a)^n := pow_pos (by positivity) _
  have hs' : (n:ℝ)^4 < (1/(16*K)) * (9/a)^n := (div_lt_iff₀ hrpos).mp hs
  have hg : (16*K)*((n:ℝ)^4) < (9/a)^n := by
    calc
      _ < (16*K)*((1/(16*K))*(9/a)^n) := by gcongr
      _ = _ := by field_simp
  have hpow : ((n:ℝ)+1)^4 ≤ (2*n)^4 := by gcongr; linarith
  have hsmall : K*((n:ℝ)+1)^4 < (9/a)^n := calc
    _ ≤ K*(2*n)^4 := by gcongr
    _ = _ := by ring
    _ < _ := hg
  exact ⟨n,hn,(lt_div_iff₀ (pow_pos ha _)).mp (by simpa [div_pow] using hsmall)⟩

theorem field_failure {x K : ℝ} (hx : 1 < x) (hcut : x^3 < 9*(x-1))
    (hK : 0 < K) (N : ℕ) :
    ∃ (n r : ℕ) (v : Fin n → Vec F r), N < n ∧ IsAdmissible (doubled F v) ∧
      K * rho (doubled F v) x < 1 := by
  have ht : 0 < x-1 := sub_pos.mpr hx
  have hx' : 0 < x := by linarith
  obtain ⟨n,hn,hs⟩ := choose_size (a := x^3/(x-1)) (by positivity) ((div_lt_iff₀ ht).mpr hcut) hK N
  obtain ⟨r,v,had,h⟩ := field_envelope F n (by omega)
  refine ⟨n,r,v,hn,had,(mul_le_mul_of_nonneg_left (h x hx) hK.le).trans_lt ?_⟩
  rw [show x^3/(9*(x-1)) = (x^3/(x-1))/9 by field_simp,div_pow]
  rw [←mul_div_assoc,←mul_div_assoc]
  apply (div_lt_one (by positivity)).mpr
  linarith only [hs]

omit [Fintype F] in
private theorem uniform_pair : Representable F (uniformMatroid 1 2) := by
  let v : Fin 2 → Vec F 1 := fun _ _ => 1
  refine ⟨1,v,fun I _ => ?_⟩
  change I.ncard ≤ 1 ↔ LinearIndepOn F v I
  constructor
  · intro h
    have hs : I.Subsingleton := Set.ncard_le_one_iff_subsingleton.mp h
    haveI : Subsingleton I := hs.coe_sort
    apply (linearIndependent_subsingleton_index_iff _).mpr
    intro i he
    have hh := congrFun he (0 : Fin 1)
    simp [v] at hh
  · intro h
    have hd := LinearIndependent.fintype_card_le_finrank h
    rw [Set.fintypeCard_eq_ncard] at hd
    simpa [Vec] using hd

/-- The original threshold problem restricted to matroids representable over F. -/
def goodParameters (F : Type*) [Field F] : Set ℝ :=
  {a | 0 ≤ a ∧ ∀ (α : Type) (M : Matroid α) [M.Finite],
    Representable F M → IsAdmissible M → 1 ≤ rho M a}

theorem fixed_field_threshold {c : ℝ}
    (hc : IsGreatest {s : ℝ | s^3-9*s+9=0} c) :
    IsLeast (goodParameters F) c := by
  refine ⟨⟨le_trans (by norm_num : (0:ℝ) ≤ 2) (xs_facts hc).1.le,
    fun _ M _ _ had => thm_1_1_sufficiency hc M had⟩,?_⟩
  rintro a ⟨hpos,hall⟩
  by_contra! hlt
  by_cases ha : a < 2
  · have hb := hall _ (uniformMatroid 1 2) (uniform_pair F) admissible_uniform_one_two
    rw [rho_uniform_one_two] at hb
    nlinarith [mul_pos (sub_pos.mpr ha) (show 0 < 2+a by linarith)]
  · have ha2 : 2 ≤ a := le_of_not_gt ha
    obtain ⟨n,r,v,_,had,hfail⟩ := field_failure F (x := a) (K := 1)
      (by linarith) (cube_lt_of_lt_xs hc ha2 hlt) zero_lt_one 0
    have := hall _ (doubled F v) (doubled_rep F v) had
    linarith

theorem binary_threshold {c : ℝ} (hc : IsGreatest {s : ℝ | s^3-9*s+9=0} c) :
    IsLeast (goodParameters (ZMod 2)) c := fixed_field_threshold (ZMod 2) hc

/-- Within the interval of interest, the same family realizes the universal
exponential rate to within a polynomial factor, simultaneously at every x. -/
theorem matching_envelope {c : ℝ} (hc : IsGreatest {s : ℝ | s^3-9*s+9=0} c)
    (n : ℕ) (hn : 0 < n) :
    ∃ (r : ℕ) (v : Fin n → Vec F r), IsAdmissible (doubled F v) ∧
    ∀ x ∈ Set.Icc 2 c, let a := x^3/(9*(x-1))
      a^n ≤ rho (doubled F v) x ∧ rho (doubled F v) x ≤ ((n:ℝ)+1)^4*a^n := by
  obtain ⟨r,v,had,hu⟩ := field_envelope F n hn
  refine ⟨r,v,had,fun x hx => ⟨?_,hu x (lt_of_lt_of_le (by norm_num) hx.1)⟩⟩
  have ht : 0 < x-1 := by linarith [hx.1]
  have hx0 : 0 < x := by linarith
  have ha : 0 < x^3/(9*(x-1)) := by positivity
  have hrate : cFun x ≤ 1 := by
    have hh := cube_le_of_le_xs hc hx.1 hx.2
    rw [cFun,Real.sqrt_le_iff]
    exact ⟨zero_le_one,by simpa using (div_le_one (by positivity)).mpr hh⟩
  have hp : 0 < cFun x := Real.sqrt_pos_of_pos ha
  have hsize : (doubled F v).E.ncard = 2*n := by simp [doubled_ground,Nat.mul_comm]
  have hlow := thm_1_2 hc (doubled F v) had hx
  rw [hsize] at hlow
  calc
    _ = (cFun x)^(2*n) := by rw [pow_mul,cFun,Real.sq_sqrt ha.le]
    _ ≤ (cFun x)^(((2*n : ℕ) : ℤ) - 2*(numComponents (doubled F v) : ℤ)) := by
      rw [←zpow_natCast]
      apply zpow_le_zpow_right_of_le_one₀ hp hrate
      omega
    _ ≤ _ := hlow

/-- Existence of the largest root, an exact isolating interval, and minimality
for the fixed field. The interval endpoints are rationals in Lean. -/
theorem exact_threshold :
    ∃ c : ℝ, 2.2266815969 < c ∧ c < 2.2266815970 ∧
      IsGreatest {s : ℝ | s^3-9*s+9=0} c ∧ IsLeast (goodParameters F) c := by
  let f := fun s : ℝ => s^3-9*s+9
  have hcont : ContinuousOn f (Set.Icc 2.2266815969 2.2266815970) := by
    dsimp [f]; fun_prop
  have hsign : 0 ∈ Set.Icc (f 2.2266815969) (f 2.2266815970) := by
    constructor <;> norm_num [f]
  obtain ⟨c,⟨hlo,hhi⟩,hr⟩ := intermediate_value_Icc (by norm_num) hcont hsign
  have hg : IsGreatest {s : ℝ | s^3-9*s+9=0} c := by
    refine ⟨hr,?_⟩
    intro b hb
    by_contra! hcb
    change f b = 0 at hb
    have hq : 0 < b^2+b*c+c^2-9 := by nlinarith
    dsimp [f] at hr hb
    nlinarith [mul_pos (sub_pos.mpr hcb) hq]
  refine ⟨c,lt_of_le_of_ne hlo ?_,lt_of_le_of_ne hhi ?_,hg,fixed_field_threshold F hg⟩
  · rintro rfl; norm_num [f] at hr
  · rintro rfl; norm_num [f] at hr

end
end FieldThreshold

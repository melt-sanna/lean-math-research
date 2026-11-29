import Results.TutteThreshold.Solution.Bridge

open Finset
open Results.TutteThreshold
namespace FieldThreshold
noncomputable section
abbrev unitWeights {ι : Type*} (_ : ι) : Wt := (1,1)

/-- Upper bound at the positive horizontal axis from deletion and contraction. -/
theorem rank_axis_bound {ι : Type*} [DecidableEq ι] {t : ℝ} (ht : 0 < t)
    (M : RkMat ι) :
    M.Z t (-1) unitWeights ≤ t^(M.r M.E) * (t⁻¹+1)^M.E.card := by
  let u := t⁻¹+1
  have htu : t*u = t+1 := by dsimp [u]; field_simp; ring
  change _ ≤ t^_ * u^_
  generalize hsize : M.E.card = m
  induction m generalizing M with
  | zero =>
    have he := card_eq_zero.mp hsize
    rw [M.Z_empty _ _ _ he,he,M.r_empty]; simp
  | succ m ih =>
    obtain ⟨e,he⟩ : M.E.Nonempty := card_pos.mp (by omega)
    have hm : (M.E.erase e).card = m := by rw [card_erase_of_mem he,hsize]; omega
    have hd := ih (M.del e) hm
    simp only [RkMat.del_E,RkMat.del_r] at hd
    rcases M.posit_trichotomy he with hloop | hcol | ⟨hs,hr⟩
    · rw [M.Z_loop _ _ _ he hloop]
      simp only [neg_mul,one_mul,add_neg_cancel,zero_mul]
      dsimp [u]
      positivity
    · rw [M.Z_coloop _ _ _ he hcol,←hcol,pow_succ,pow_succ]
      simp only [mul_one]
      calc
        _ ≤ (t+1)*(t^(M.r (M.E.erase e))*u^m) := by gcongr
        _ = _ := by rw [←htu]; ring
    · have hc := ih (M.con e he) hm
      have hce : (M.con e he).r (M.con e he).E = M.r M.E - 1 := by
        simp [RkMat.con_r,insert_erase he,hs]
      have hpos : 1 ≤ M.r M.E := hs ▸ M.r_le_r_E (singleton_subset_iff.mpr he)
      have hp : t^(M.r M.E) = t^(M.r M.E - 1)*t := by
        conv_lhs => rw [show M.r M.E = M.r M.E - 1 + 1 by omega, pow_succ]
      rw [hce] at hc
      rw [M.Z_ord _ _ _ he hs hr]
      simp only [one_mul]
      rw [hr] at hd
      calc
        _ ≤ t^(M.r M.E)*u^m + t^(M.r M.E-1)*u^m := add_le_add hd hc
        _ = t^(M.r M.E-1)*u^m*(t+1) := by rw [hp]; ring
        _ = _ := by rw [←htu,hp,pow_succ]; ring

end
end FieldThreshold

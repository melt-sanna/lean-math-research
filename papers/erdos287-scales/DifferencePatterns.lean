import Density

namespace EgyptianWindow
open Finset

/-- Encode occupied dyadic scales by differences of integer offsets. Divisibility
makes a pair of prime forms produce two *consecutive* omitted denominators. -/
theorem difference_pattern (B : ℕ → Prop) (rich : Dense B) (k : ℕ) :
    ∃ (F : Finset ℕ) (s : ℕ) (P : ℕ → Prop), F.card = k ∧ Dense P ∧
      (∀ j, P j → B (j+s)) ∧ (∀ x ∈ F, 0 < x) ∧
      ∀ x ∈ F, ∀ y ∈ F, x < y → y-x ∣ x ∧
        ∃ f ≤ s, 2^(s-f) ≤ y-x ∧ 16*(y-x) ≤ 17*2^(s-f) ∧ ∀ j, P j → B (j+f) := by
  classical
  induction k with
  | zero => exact ⟨∅,0,B,by simp,rich,by simp,by simp,by simp⟩
  | succ k ih =>
    obtain ⟨F,s,P,sz,den,anchor,pos,edges⟩ := ih
    let U := F.sup id
    let V := U.factorial
    have vp : 0 < V := Nat.factorial_pos _
    obtain ⟨h,hh,sh⟩ := dense_shift den (16*(V+U)+1)
    have huge : 16*(V+U) ≤ 2^h := by have := Nat.lt_two_pow_self (n := h); omega
    let L := (2^h/V+1)*V
    let c := (L+U).factorial
    have cp : 0 < c := Nat.factorial_pos _
    have up (x : ℕ) (hx : x ∈ F) : x ≤ U := le_sup (f := id) hx
    have left : 2^h ≤ L := by
      have hr := Nat.mod_lt (2^h) vp
      have hd := Nat.div_add_mod (2^h) V
      dsimp only [L]
      rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm (2^h/V) V]
      omega
    have right : L ≤ 2^h+V := by
      dsimp only [L]; rw [Nat.add_mul,Nat.one_mul]
      have := Nat.div_mul_le_self (2^h) V; omega
    let g (x : ℕ) := c+L+x
    let E := (F.image g)
    have Lp : 0 < L := (Nat.two_pow_pos h).trans_le left
    have nc : c ∉ E := by
      rintro hc
      obtain ⟨x,_,hx⟩ := mem_image.mp hc
      dsimp [g] at hx; omega
    refine ⟨insert c E,s+h,(fun j => P j ∧ P (j+h)),?_,sh,?_,?_,?_⟩
    · rw [card_insert_of_notMem nc,show E.card=F.card from card_image_of_injective _ (by
        intro x y he; dsimp [g] at he; omega),sz]
    · intro j hj
      convert anchor (j+h) hj.2 using 1; omega
    · intro x hx
      rcases mem_insert.mp hx with rfl | hx
      · exact cp
      · obtain ⟨x,_,rfl⟩ := mem_image.mp hx; dsimp [g]; omega
    · intro x hx y hy hxy
      rcases mem_insert.mp hy with rfl | hy
      · rcases mem_insert.mp hx with rfl | hx
        · omega
        · obtain ⟨x,_,rfl⟩ := mem_image.mp hx; dsimp [g] at hxy; omega
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
      rcases mem_insert.mp hx with rfl | hx
      · have uv := up v hv
        have dif : g v-c=L+v := by dsimp [g]; omega
        rw [dif]
        refine ⟨Nat.dvd_factorial (by omega) (by omega : L+v ≤ L+U),s,by omega,?_,?_,fun j hj => anchor j hj.1⟩
        · rw [Nat.add_sub_cancel_left]; omega
        · rw [Nat.add_sub_cancel_left]; omega
      · obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
        have uv : u < v := by dsimp [g] at hxy; omega
        obtain ⟨dvd,f,hf,lo,hi,ok⟩ := edges u hu v hv uv
        have dif : g v-g u=v-u := by dsimp [g]; omega
        have dv : v-u ∣ V := Nat.dvd_factorial (by omega) ((Nat.sub_le ..).trans (up v hv))
        have dl : v-u ∣ L := dvd_trans dv (dvd_mul_left ..)
        have dc : v-u ∣ c := Nat.dvd_factorial (by omega) (by have := up v hv; omega : v-u ≤ L+U)
        rw [dif]
        refine ⟨dvd_add (dvd_add dc dl) dvd,f+h,by omega,?_,?_,?_⟩
        · simpa only [show s+h-(f+h)=s-f by omega] using lo
        · simpa only [show s+h-(f+h)=s-f by omega] using hi
        · intro j hj
          convert ok (j+h) hj.2 using 1; omega

#print axioms difference_pattern
end EgyptianWindow

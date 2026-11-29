import Vendor.LemAGenMod
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Group.Finset

open Finset
namespace EgyptianWindow

/-- Every representation of one with maximum denominator M has a consecutive gap of at least 3. -/
def Good (M : ℕ) : Prop :=
  ∀ S : Finset ℕ, M ∈ S → (∀ n ∈ S, 2 ≤ n ∧ n ≤ M) →
    (∑ n ∈ S, (n : ℚ)⁻¹) = 1 →
    ∃ x ∈ S, ∃ y ∈ S, x+3 ≤ y ∧ ∀ z ∈ S, z ≤ x ∨ y ≤ z

private theorem smaller_term {S : Finset ℕ} {b : ℕ}
    (bound : ∀ n ∈ S, n ≤ 2*b) (total : (∑ n ∈ S, (n:ℚ)⁻¹) = 1) :
    ∃ n ∈ S, n ≤ b := by
  by_contra! none
  have incl : S ⊆ Ioc b (2*b) := fun n hn => mem_Ioc.mpr ⟨none n hn,bound n hn⟩
  have hc := card_le_card incl
  simp only [Nat.card_Ioc] at hc
  have hs : S.card ≤ b := by omega
  have hp : (0:ℚ) < (b:ℚ)+1 := by positivity
  have hh := sum_le_sum (s := S) (fun n hn => inv_anti₀ hp
    (show (b:ℚ)+1 ≤ n by exact_mod_cast (none n hn)))
  rw [total] at hh
  simp only [sum_const,nsmul_eq_mul] at hh
  rw [←div_eq_mul_inv,le_div_iff₀ hp,one_mul] at hh
  have : (S.card:ℚ) ≤ b := by exact_mod_cast hs
  linarith

theorem free_of_bound {S : Finset ℕ} {p K M : ℕ}
    (hp : p.Prime) (Kpos : 1 ≤ K) (large : K*K.factorial < p) (limit : M ≤ K*p)
    (bound : ∀ n ∈ S, 2 ≤ n ∧ n ≤ M) (total : (∑ n ∈ S, (n:ℚ)⁻¹) = 1) :
    ∀ n ∈ S, ¬ p ∣ n := by
  have : Fact p.Prime := ⟨hp⟩
  intro n hn hd
  apply LemAGen.lemA_gen (p := p) Kpos large (fun x hx => by have := (bound x hx).1; omega) _ ⟨n,hn,hd⟩ total
  intro x hx hxdiv
  obtain ⟨j,rfl⟩ := hxdiv
  have hpos := (bound _ hx).1
  have hle := (bound _ hx).2.trans limit
  refine ⟨j,?_,?_,Nat.mul_comm ..⟩
  · by_contra! h; have : j=0 := by omega
    simp [this] at hpos
  · rw [Nat.mul_comm] at hle
    exact Nat.le_of_mul_le_mul_right hle hp.pos

theorem gap_of_hole {S : Finset ℕ} {b M : ℕ} (hM : M ∈ S) (lower : b+2 ≤ M)
    (nb : b ∉ S) (nb' : b+1 ∉ S) (small : ∃ w ∈ S, w ≤ b) :
    ∃ x ∈ S, ∃ y ∈ S, x+3 ≤ y ∧ ∀ z ∈ S, z ≤ x ∨ y ≤ z := by
  obtain ⟨w,hw,hwle⟩ := small
  let L := S.filter (· ≤ b)
  let R := S.filter (b < ·)
  have hl : L.Nonempty := ⟨w,mem_filter.mpr ⟨hw,hwle⟩⟩
  have hr : R.Nonempty := ⟨M,mem_filter.mpr ⟨hM,by omega⟩⟩
  obtain ⟨hx,hxle⟩ := mem_filter.mp (L.max'_mem hl)
  obtain ⟨hy,hyle⟩ := mem_filter.mp (R.min'_mem hr)
  have hxne : L.max' hl ≠ b := by rintro he; exact nb (he ▸ hx)
  have hyne : R.min' hr ≠ b+1 := by rintro he; exact nb' (he ▸ hy)
  refine ⟨_,hx,_,hy,by omega,?_⟩
  intro z hz
  by_cases left : z ≤ b
  · exact Or.inl (L.le_max' _ (mem_filter.mpr ⟨hz,left⟩))
  · exact Or.inr (R.min'_le _ (mem_filter.mpr ⟨hz,by omega⟩))

/-- Adjacent multiples of two excluded primes certify a whole interval of maxima. -/
theorem good_interval {b p q K M : ℕ} (hp : p.Prime) (hq : q.Prime)
    (Kpos : 1 ≤ K) (lp : K*K.factorial < p) (lq : K*K.factorial < q)
    (bounds : 2*b ≤ K*p ∧ 2*b ≤ K*q) (hb : p ∣ b) (hb' : q ∣ b+1)
    (lower : b+2 ≤ M) (upper : M ≤ 2*b) : Good M := by
  intro S hM lim total
  have f := free_of_bound hp Kpos lp (upper.trans bounds.1) lim total
  have f' := free_of_bound hq Kpos lq (upper.trans bounds.2) lim total
  have nb : b ∉ S := fun h => f _ h hb
  have nb' : b+1 ∉ S := fun h => f' _ h hb'
  obtain ⟨w,hw,hwle⟩ := smaller_term (fun x hx => (lim x hx).2.trans upper) total
  exact gap_of_hole hM lower nb nb' ⟨w,hw,hwle⟩

#print axioms good_interval
end EgyptianWindow

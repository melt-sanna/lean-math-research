import ReservoirConcentration

open Finset Real BernoulliBits ReservoirConcentration
namespace RoundGraph
variable {V : Type*} [DecidableEq V] [Fintype V]

def tag (b : Bool) : V ↪ V × Bool := ⟨fun u => (u,b),fun _ _ h => congrArg Prod.fst h⟩
def tags (b : Bool) (S : Finset V) := S.map (tag b)

omit [Fintype V] [DecidableEq V] in
@[simp] theorem in_tags (a : V) (b j : Bool) (S : Finset V) :
    (a,j) ∈ tags b S ↔ a ∈ S ∧ j=b := by simp [tags,tag,Prod.ext_iff,eq_comm]

def cl (H : V → Finset V) (u : V) := insert u (H u)
noncomputable def bias (H : V → Finset V) (r : ℝ) (z : V × Bool) : ℝ :=
  if z.2 then 1/(2*(1-r)^(cl H z.1).card) else r
noncomputable def bits (V : Type*) [Fintype V] := (univ : Finset (V×Bool)).toList

def yes (P : Finset V) := tags true P
def no (H : V → Finset V) (skip P : Finset V) := tags false ((P.biUnion (cl H)) \ skip)
def free (H : V → Finset V) (skip : Finset V) (S : Finset (V×Bool)) : Finset V :=
  univ.filter fun u => (u,true) ∈ S ∧ Disjoint (tags false (cl H u \ skip)) S
def chosen (H : V → Finset V) (S : Finset (V×Bool)) : Finset V :=
  univ.filter fun u => (u,false) ∈ S ∧ Disjoint (tags false (H u)) S

omit [Fintype V] [DecidableEq V] in
private theorem coin_disjoint (P Q : Finset V) : Disjoint (tags true P) (tags false Q) := by
  apply Finset.disjoint_left.mpr; rintro ⟨u,_|_⟩ hp hq <;> simp_all

theorem pass (H : V → Finset V) (skip P : Finset V) (S : Finset (V×Bool)) :
    test (yes P) (no H skip P) S = if P ⊆ free H skip S then 1 else 0 := by
  have eqn : yes P ⊆ S ∧ Disjoint (no H skip P) S ↔ P ⊆ free H skip S := by
    constructor
    · rintro ⟨hY,hN⟩ u hu
      apply mem_filter.mpr
      refine ⟨mem_univ _,hY ((in_tags ..).mpr ⟨hu,rfl⟩),?_⟩
      apply hN.mono_left
      rintro ⟨a,j⟩ ha
      obtain ⟨ht,rfl⟩ := (in_tags ..).mp ha
      have hh := mem_sdiff.mp ht
      exact (in_tags ..).mpr ⟨mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨u,hu,hh.1⟩,hh.2⟩,rfl⟩
    · intro hP
      constructor
      · rintro ⟨a,j⟩ ha
        obtain ⟨hu,rfl⟩ := (in_tags ..).mp ha
        exact (mem_filter.mp (hP hu)).2.1
      · apply Finset.disjoint_left.mpr; rintro ⟨a,j⟩ ha hs
        obtain ⟨ht,rfl⟩ := (in_tags a false j ((P.biUnion (cl H)) \ skip)).mp ha
        obtain ⟨hc,ho⟩ := mem_sdiff.mp ht
        obtain ⟨u,hu,hh⟩ := mem_biUnion.mp hc
        exact Finset.disjoint_left.mp (mem_filter.mp (hP hu)).2.2
          ((in_tags ..).mpr ⟨mem_sdiff.mpr ⟨hh,ho⟩,rfl⟩) hs
  simp only [test,eqn]

theorem pass_prob (H : V → Finset V) (skip P : Finset V) (r : ℝ) :
    avg (bias H r) (bits V) (test (yes P) (no H skip P)) =
      (∏ u ∈ P, (1/(2*(1-r)^(cl H u).card))) * (1-r)^((P.biUnion (cl H)) \ skip).card := by
  unfold yes no
  rw [cylinder (bits V) (Finset.nodup_toList _) _ _ (by simp [bits]) (by simp [bits]) (coin_disjoint ..)]
  simp [tags,tag,bias]

private theorem lower (r : ℝ) (hr : r ≤ 1) (k : ℕ) : 1-r*k ≤ (1-r)^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h := mul_le_mul_of_nonneg_right ih (by linarith : 0 ≤ 1-r)
    rw [pow_succ]; push_cast; nlinarith [mul_nonneg (sq_nonneg r) (Nat.cast_nonneg k)]

omit [Fintype V] in
theorem valid_bias (H : V → Finset V) (r D : ℝ) (hr : 0 ≤ r) (hr' : r ≤ 1)
    (deg : ∀ u, ((H u).card:ℝ) ≤ D) (small : r*(D+1) ≤ 1/2) :
    ∀ z, 0 ≤ bias H r z ∧ bias H r z ≤ 1 := by
  rintro ⟨u,_|_⟩
  · exact ⟨hr,hr'⟩
  · have hc : ((cl H u).card:ℝ) ≤ D+1 :=
      (by exact_mod_cast card_insert_le u (H u) : ((cl H u).card:ℝ) ≤ (H u).card+1).trans
      (by linarith [deg u])
    have hpow := lower r hr' (cl H u).card
    have hh := mul_le_mul_of_nonneg_left hc hr
    have pos : 0 < 2*(1-r)^(cl H u).card := by linarith
    change 0 ≤ 1/_ ∧ 1/_ ≤ _
    exact ⟨(one_div_pos.mpr pos).le,(div_le_one pos).mpr (by linarith)⟩

theorem singleton_prob (H : V → Finset V) (v u : V) (r : ℝ) (hr : 0 ≤ r) (hr' : r < 1) :
    avg (bias H r) (bits V) (test (yes {u}) (no H {v} {u})) ≤ 1/(2*(1-r)) := by
  rw [pass_prob]
  simp only [prod_singleton, singleton_biUnion]
  have h : 0 < 1-r := by linarith
  have card : (cl H u).card ≤ (cl H u \ {v}).card+1 := by
    have hh := card_sdiff_add_card_inter (cl H u) {v}
    have cap := card_le_card (inter_subset_right (s₁ := cl H u) (s₂ := {v}))
    simp only [card_singleton] at cap; omega
  have pw := pow_le_pow_of_le_one h.le (by linarith : 1-r ≤ 1) card
  rw [pow_succ] at pw
  apply (le_div_iff₀ (by positivity)).mpr
  field_simp
  nlinarith

theorem pair_prob (H : V → Finset V) (P : Finset V) (hP : P.card=2)
    (r : ℝ) (hr : 0 ≤ r) (hr' : r < 1) :
    (1:ℝ)/4 ≤ avg (bias H r) (bits V) (test (yes P) (no H ∅ P)) := by
  rw [pass_prob]
  obtain ⟨a,b,hab,rfl⟩ := card_eq_two.mp hP
  simp only [prod_insert (show a ∉ ({b}:Finset V) by simpa using hab),prod_singleton,
    biUnion_insert,singleton_biUnion,sdiff_empty]
  have h : 0 < 1-r := by linarith
  have pw := pow_le_pow_of_le_one h.le (by linarith : 1-r ≤ 1) (card_union_le (cl H a) (cl H b))
  rw [pow_add] at pw
  field_simp
  linarith

#print axioms singleton_prob
#print axioms pair_prob

omit [Fintype V] in
theorem weight (H : V → Finset V) (P skip : Finset V) (hP : P.card ≤ 2)
    (r D : ℝ) (hr : 0 ≤ r) (hr' : r ≤ 1) (deg : ∀ u, ((H u).card:ℝ) ≤ D)
    (small : r*(D+1) ≤ 1/2) :
    (∑ z ∈ yes P ∪ no H skip P, bias H r z) ≤ 4 := by
  have hv := valid_bias H r D hr hr' deg small
  have card : (((P.biUnion (cl H)) \ skip).card:ℝ) ≤ P.card*(D+1) := by
    calc
      _ ≤ ((P.biUnion (cl H)).card:ℝ) := by exact_mod_cast card_le_card sdiff_subset
      _ ≤ ∑ u ∈ P, ((cl H u).card:ℝ) := by exact_mod_cast card_biUnion_le
      _ ≤ ∑ _u ∈ P, (D+1) := sum_le_sum (fun u _ => by
        have hc : ((cl H u).card:ℝ) ≤ (H u).card+1 := by exact_mod_cast card_insert_le u (H u)
        linarith [deg u])
      _ = _ := by simp; ring
  rw [sum_union (show Disjoint (yes P) (no H skip P) from coin_disjoint ..)]
  have top : (∑ z ∈ yes P, bias H r z) ≤ (P.card:ℝ) := by
    calc
      _ ≤ ∑ _z ∈ yes P, (1:ℝ) := sum_le_sum fun z _ => (hv z).2
      _ = _ := by simp [yes,tags]
  have bot : (∑ z ∈ no H skip P, bias H r z) = ((P.biUnion (cl H)) \ skip).card*r := by
    simp [no,tags,tag,bias]
  have hpr : (P.card:ℝ) ≤ 2 := by exact_mod_cast hP
  rw [bot]
  nlinarith [mul_le_mul_of_nonneg_right card hr,mul_le_mul_of_nonneg_left small (Nat.cast_nonneg P.card)]

omit [Fintype V] in
theorem degree_load (H : V → Finset V) (v : V) (C : ℕ)
    (symm : ∀ a b, a ∈ H b ↔ b ∈ H a)
    (codeg : ∀ a b, a ≠ b → (H a ∩ H b).card ≤ C) (z : V×Bool) :
    load (H v) (fun u => yes {u} ∪ no H {v} {u}) z ≤ C+1 := by
  rcases z with ⟨a,_|_⟩
  · by_cases he : a=v
    · subst a; simp [load,yes,no]
    · have incl : (H v).filter (fun u => (a,false) ∈ yes {u} ∪ no H {v} {u}) ⊆
          insert a (H v∩H a) := by
        intro u hu
        obtain ⟨hv,hm⟩ := mem_filter.mp hu
        have hh : a ∈ cl H u := by simpa [yes,no,he] using hm
        rcases mem_insert.mp hh with rfl | ha
        · exact mem_insert_self ..
        · exact mem_insert_of_mem (mem_inter.mpr ⟨hv,(symm _ _).mp ha⟩)
      exact (card_le_card incl).trans ((card_insert_le ..).trans (by have := codeg v a (Ne.symm he); omega))
  · have incl : (H v).filter (fun u => (a,true) ∈ yes {u} ∪ no H {v} {u}) ⊆ {a} := by
      intro u hu
      have he : a=u := by simpa [yes,no] using (mem_filter.mp hu).2
      simp [he]
    have HH := card_le_card incl
    simp only [card_singleton] at HH
    exact HH.trans (by omega)

omit [Fintype V] in
theorem matching_touch (E : Finset (Finset V)) (D : Finset V)
    (matching : ∀ P ∈ E, ∀ Q ∈ E, P ≠ Q → Disjoint P Q) :
    (E.filter (fun P => ¬Disjoint P D)).card ≤ D.card := by
  classical
  let S := E.filter (fun P => ¬Disjoint P D)
  have pick (P : Finset V) (hP : P ∈ S) : ∃ v, v ∈ P ∧ v ∈ D :=
    Finset.not_disjoint_iff.mp (mem_filter.mp hP).2
  let f (P : S) : D := ⟨(pick P.1 P.2).choose,(pick P.1 P.2).choose_spec.2⟩
  have inj : Function.Injective f := by
    intro P Q he
    apply Subtype.ext
    by_contra hn
    have eqn := congrArg Subtype.val he
    change (pick P.1 P.2).choose = (pick Q.1 Q.2).choose at eqn
    exact Finset.disjoint_left.mp (matching _ (mem_filter.mp P.2).1 _ (mem_filter.mp Q.2).1 hn)
      (pick _ P.2).choose_spec.1 (eqn.symm ▸ (pick _ Q.2).choose_spec.1)
  simpa [S] using Fintype.card_le_of_injective f inj

omit [Fintype V] in
theorem pair_load (H : V → Finset V) (E : Finset (Finset V))
    (symm : ∀ a b, a ∈ H b ↔ b ∈ H a)
    (matching : ∀ P ∈ E, ∀ Q ∈ E, P ≠ Q → Disjoint P Q) (z : V×Bool) :
    load E (fun P => yes P∪no H ∅ P) z ≤ (H z.1).card+1 := by
  rcases z with ⟨a,_|_⟩
  · have incl : E.filter (fun P => (a,false) ∈ yes P ∪ no H ∅ P) ⊆
        E.filter (fun P => ¬Disjoint P (cl H a)) := by
      intro P hP
      obtain ⟨hE,hm⟩ := mem_filter.mp hP
      have hh : ∃ x ∈ P, a=x ∨ a ∈ H x := by simpa [yes,no,cl] using hm
      obtain ⟨x,hx,he⟩ := hh
      exact mem_filter.mpr ⟨hE,Finset.not_disjoint_iff.mpr ⟨x,hx,mem_insert.mpr
        (he.imp Eq.symm (symm _ _).mp)⟩⟩
    exact (card_le_card incl).trans ((matching_touch _ _ matching).trans (card_insert_le ..))
  · have incl : E.filter (fun P => (a,true) ∈ yes P ∪ no H ∅ P) ⊆
        E.filter (fun P => ¬Disjoint P {a}) := by
      intro P hp; simpa [yes,no] using hp
    have h := (card_le_card incl).trans (matching_touch _ _ matching)
    simp only [card_singleton] at h
    exact h.trans (by omega)

theorem degree_tail (H : V → Finset V) (v : V) (C : ℕ)
    (symm : ∀ a b, a ∈ H b ↔ b ∈ H a)
    (codeg : ∀ a b, a ≠ b → (H a∩H b).card ≤ C)
    (r D a ε : ℝ) (hr : 0 ≤ r) (hr' : r < 1)
    (deg : ∀ u, ((H u).card:ℝ) ≤ D) (small : r*(D+1) ≤ 1/2)
    (ha : 0 < a) (he : 0 < ε)
    (lin : 2*a*(C+1) ≤ ε) (quad : 16*a*(C+1)*D ≤ ε^2) :
    avg (bias H r) (bits V) (fun S => if D/(2*(1-r))+ε ≤ ((H v∩free H ∅ S).card:ℝ)
      then (1:ℝ) else 0) ≤ exp (-a) := by
  classical
  let Y := fun u : V => yes {u}
  let N := fun u : V => no H {v} {u}
  let f := count (H v) Y N
  let p := bias H r
  have hp := valid_bias H r D hr hr'.le deg small
  have HA := read_tails p hp (bits V) (Finset.nodup_toList _) (H v) Y N (C+1) 4 a ε
    (by positivity) ha he (fun z _ => by exact_mod_cast degree_load H v C symm codeg z)
    (fun u _ => weight H {u} {v} (by simp) r D hr hr'.le deg small) lin (by
      have HH := mul_le_mul_of_nonneg_left (deg v) (show 0 ≤ 16*a*(C+1) by positivity)
      linarith)
  have mean : avg p (bits V) f ≤ D/(2*(1-r)) := by
    rw [show avg p (bits V) f = ∑ u ∈ H v, avg p (bits V) (test (Y u) (N u)) from
      BernoulliBits.sum (bits V) (H v) _]
    calc
      _ ≤ ∑ _u ∈ H v, (1/(2*(1-r))) := sum_le_sum fun u _ => singleton_prob H v u r hr hr'
      _ ≤ _ := by
        simp only [sum_const,nsmul_eq_mul]
        rw [mul_one_div]
        exact div_le_div_of_nonneg_right (deg v) (by linarith)
  have major (S : Finset (V×Bool)) : ((H v∩free H ∅ S).card:ℝ) ≤ f S := by
    change _ ≤ ∑ u ∈ H v, test (yes {u}) (no H {v} {u}) S
    simp_rw [pass,singleton_subset_iff,←sum_filter]
    simp only [sum_const,nsmul_eq_mul,mul_one]
    apply Nat.cast_le.mpr; apply card_le_card
    intro u hu
    obtain ⟨hh,hfree⟩ := mem_inter.mp hu
    obtain ⟨hcoin,hn⟩ := (mem_filter.mp hfree).2
    refine mem_filter.mpr ⟨hh,mem_filter.mpr ⟨mem_univ _,hcoin,hn.mono_left ?_⟩⟩
    rintro ⟨w,j⟩ hw
    obtain ⟨hh',rfl⟩ := (in_tags w false j (cl H u \ {v})).mp hw
    exact (in_tags ..).mpr ⟨mem_sdiff.mpr ⟨(mem_sdiff.mp hh').1,notMem_empty _⟩,rfl⟩
  apply le_trans _ HA.1
  apply mono hp
  intro S _
  change (if _ then (1:ℝ) else 0) ≤ (if avg p (bits V) f+ε ≤ f S then 1 else 0)
  split_ifs <;> linarith [major S]

theorem pair_tail (H : V → Finset V) (E : Finset (Finset V))
    (symm : ∀ a b, a ∈ H b ↔ b ∈ H a)
    (matching : ∀ P ∈ E, ∀ Q ∈ E, P ≠ Q → Disjoint P Q) (sz : ∀ P ∈ E, P.card=2)
    (r D a β : ℝ) (hr : 0 ≤ r) (hr' : r < 1)
    (deg : ∀ u, ((H u).card:ℝ) ≤ D) (small : r*(D+1) ≤ 1/2)
    (ha : 0 < a) (hb : 0 < β) (nz : E.Nonempty)
    (lin : 2*a*(D+1) ≤ β*E.card) (quad : 16*a*(D+1) ≤ β^2*E.card) :
    avg (bias H r) (bits V) (fun S => if ((E.filter (fun P => P ⊆ free H ∅ S)).card:ℝ) ≤
      (1/4-β)*E.card then (1:ℝ) else 0) ≤ exp (-a) := by
  classical
  let f := count E yes (no H ∅)
  let p := bias H r
  have hp := valid_bias H r D hr hr'.le deg small
  have hD : 0 ≤ D := by
    obtain ⟨P,hP⟩ := nz
    obtain ⟨v,_⟩ := (card_pos.mp (by rw [sz P hP]; decide) : P.Nonempty)
    exact (Nat.cast_nonneg _).trans (deg v)
  have hc : (0:ℝ) < E.card := by exact_mod_cast card_pos.mpr nz
  have HA := read_tails p hp (bits V) (Finset.nodup_toList _) E yes (no H ∅) (D+1) 4 a
    (β*E.card) (by linarith) ha (mul_pos hb hc) (fun z _ => by
      have HH := pair_load H E symm matching z
      exact (by exact_mod_cast HH : (_:ℝ) ≤ (H z.1).card+1).trans (by linarith [deg z.1]))
    (fun P hP => weight H P ∅ (sz P hP).le r D hr hr'.le deg small) lin
    (by nlinarith [mul_le_mul_of_nonneg_right quad hc.le])
  have mean : (E.card:ℝ)/4 ≤ avg p (bits V) f := by
    rw [show avg p (bits V) f = ∑ P ∈ E, avg p (bits V) (test (yes P) (no H ∅ P)) from
      BernoulliBits.sum (bits V) E _]
    have H' := sum_le_sum (fun P hP => pair_prob H P (sz P hP) r hr hr')
    simpa [p,div_eq_mul_inv] using H'
  have id (S : Finset (V×Bool)) : f S = ((E.filter (fun P => P ⊆ free H ∅ S)).card:ℝ) := by
    dsimp [f,count]; simp_rw [pass,←sum_filter]; simp
  apply le_trans _ HA.2
  apply mono hp
  intro S _
  change (if _ then (1:ℝ) else 0) ≤ (if f S ≤ avg p (bits V) f-β*E.card then 1 else 0)
  split_ifs <;> linarith [id S]

#print axioms degree_tail
#print axioms pair_tail
end RoundGraph

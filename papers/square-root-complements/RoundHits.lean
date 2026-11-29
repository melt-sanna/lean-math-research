import RoundGraph

open Finset Real BernoulliBits RoundGraph
namespace RoundHits
variable {V : Type*} [DecidableEq V] [Fintype V]

abbrev plus (P : Finset V) := tags false P
def minus (H : V → Finset V) (P : Finset V) := tags false (P.biUnion H)

theorem pair_test (H : V → Finset V) (P : Finset V) (S : Finset (V×Bool)) :
    test (plus P) (minus H P) S = if P ⊆ chosen H S then 1 else 0 := by
  have iff : plus P ⊆ S ∧ Disjoint (minus H P) S ↔ P ⊆ chosen H S := by
    constructor
    · rintro ⟨hp,hn⟩ u hu
      apply mem_filter.mpr
      refine ⟨mem_univ _,hp ((in_tags ..).mpr ⟨hu,rfl⟩),hn.mono_left ?_⟩
      rintro ⟨a,j⟩ hh
      obtain ⟨ha,rfl⟩ := (in_tags a false j (H u)).mp hh
      exact (in_tags ..).mpr ⟨mem_biUnion.mpr ⟨u,hu,ha⟩,rfl⟩
    · intro hp
      constructor
      · rintro ⟨a,j⟩ hh
        obtain ⟨ha,rfl⟩ := (in_tags a false j P).mp hh
        exact (mem_filter.mp (hp ha)).2.1
      · apply Finset.disjoint_left.mpr; rintro ⟨a,j⟩ hh hs
        obtain ⟨ha,rfl⟩ := (in_tags a false j (P.biUnion H)).mp hh
        obtain ⟨u,hu,hau⟩ := mem_biUnion.mp ha
        exact Finset.disjoint_left.mp (mem_filter.mp (hp hu)).2.2
          ((in_tags ..).mpr ⟨hau,rfl⟩) hs
  simp only [test,iff]

omit [Fintype V] in
theorem blocker_overlap (H : V → Finset V) (P Q : Finset V) (C : ℕ)
    (dis : Disjoint P Q) (codeg : ∀ u v, u ≠ v → (H u ∩ H v).card ≤ C) :
    ((P.biUnion H)∩(Q.biUnion H)).card ≤ P.card*Q.card*C := by
  let L := P.biUnion fun u => Q.biUnion fun v => H u∩H v
  have inc : (P.biUnion H)∩(Q.biUnion H) ⊆ L := by
    intro x hx; obtain ⟨hp,hq⟩ := mem_inter.mp hx
    obtain ⟨u,hu,hxu⟩ := mem_biUnion.mp hp
    obtain ⟨v,hv,hxv⟩ := mem_biUnion.mp hq
    exact mem_biUnion.mpr ⟨u,hu,mem_biUnion.mpr ⟨v,hv,mem_inter.mpr ⟨hxu,hxv⟩⟩⟩
  calc
    _ ≤ L.card := card_le_card inc
    _ ≤ ∑ u ∈ P, (Q.biUnion (fun v => H u∩H v)).card := card_biUnion_le
    _ ≤ ∑ _u ∈ P, Q.card*C := sum_le_sum (fun u hu => by
      apply card_biUnion_le.trans
      have HH := sum_le_sum (s := Q) (fun v hv => codeg u v (fun he => Finset.disjoint_left.mp dis hu (he ▸ hv)))
      simpa using HH)
    _ = _ := by simp [mul_assoc]

theorem miss_chosen (H : V → Finset V) (E : Finset (Finset V)) (C : ℕ)
    (codeg : ∀ u v, u ≠ v → (H u∩H v).card ≤ C)
    (sz : ∀ P ∈ E, P.card=2) (nz : E.Nonempty)
    (nonedge : ∀ P ∈ E, ∀ u ∈ P, ∀ v ∈ P, v ∉ H u)
    (matching : ∀ P ∈ E, ∀ Q ∈ E, P ≠ Q → Disjoint P Q)
    (r D : ℝ) (hr : 0 < r) (hr' : r < 1) (hD : 0 ≤ D) (deg : ∀ u, ((H u).card:ℝ) ≤ D)
    (sparse : r*(D+1) ≤ 1/4) (over : 4*r*C ≤ 1/2) :
    avg (bias H r) (bits V) (fun S => if ∃ P ∈ E, P ⊆ chosen H S then (0:ℝ) else 1) ≤
      2/((E.card:ℝ)*r^2)+8*r*C := by
  classical
  have EC (P : Finset V) (hP : P ∈ E) : (plus P).card = 2 := by simp [tags,sz _ hP]
  have dit (P : Finset V) (hP : P ∈ E) : Disjoint (plus P) (minus H P) := by
    apply Finset.disjoint_left.mpr; rintro ⟨v,j⟩ hyp hyn
    obtain ⟨hv,rfl⟩ := (in_tags v false j P).mp hyp
    obtain ⟨u,hu,hv'⟩ := mem_biUnion.mp ((in_tags ..).mp hyn).1
    exact nonedge P hP u hu v hv hv'
  have mt (P) (hP : P ∈ E) (Q) (hQ : Q ∈ E) (hne : P≠Q) : Disjoint (plus P) (plus Q) := by
    apply Finset.disjoint_left.mpr; rintro ⟨v,j⟩ hp hq
    exact Finset.disjoint_left.mp (matching _ hP _ hQ hne) ((in_tags ..).mp hp).1 ((in_tags ..).mp hq).1
  have bn (P) (hP : P ∈ E) : (minus H P).card ≤ ⌈2*D⌉₊ := by
    simp only [minus,tags,card_map]
    have cum : ((P.biUnion H).card:ℝ) ≤ ∑ u ∈ P, ((H u).card:ℝ) := by exact_mod_cast card_biUnion_le
    have HH := sum_le_sum (s := P) (fun u _ => deg u)
    simp [sz _ hP] at HH
    exact_mod_cast (cum.trans (HH.trans (Nat.le_ceil _)))
  have ov (P) (hP : P ∈ E) (Q) (hQ : Q ∈ E) (hne : P≠Q) :
      (minus H P∩minus H Q).card ≤ 4*C := by
    simp only [minus,tags,←map_inter,card_map]
    simpa [sz _ hP,sz _ hQ] using blocker_overlap H P Q C (matching _ hP _ hQ hne) codeg
  have lc : r*(⌈2*D⌉₊:ℝ) ≤ 1/2 := by
    have hh := Nat.ceil_lt_add_one (show 0 ≤ 2*D by positivity)
    nlinarith [mul_le_mul_of_nonneg_left hh.le hr.le]
  let f (S : Finset (V×Bool)) := if (∑ P ∈ E, test (plus P) (minus H P) S) = 0 then (1:ℝ) else 0
  have HH := MatchingNibble.miss (bits V) (Finset.nodup_toList _) r hr hr'.le E plus (minus H)
    (4*C) ⌈2*D⌉₊ nz EC (fun _ _ => by simp [bits]) (fun _ _ => by simp [bits])
    dit mt bn ov lc (by push_cast; linarith)
  have eqn (S : Finset (V×Bool)) : f S = if ∃ P ∈ E, P ⊆ chosen H S then 0 else 1 := by
    dsimp only [f]
    simp_rw [pair_test,←sum_filter]
    simp only [sum_const,nsmul_eq_mul,mul_one,Nat.cast_eq_zero,card_eq_zero]
    by_cases h : ∃ P ∈ E, P ⊆ chosen H S
    · have hn : (E.filter (fun P => P ⊆ chosen H S)).Nonempty := by
        obtain ⟨P,hP,hc⟩ := h
        exact ⟨P,mem_filter.mpr ⟨hP,hc⟩⟩
      simp [h,hn.ne_empty]
    · have he : E.filter (fun P => P ⊆ chosen H S) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr; intro P hP; exact h ⟨P,(mem_filter.mp hP).1,(mem_filter.mp hP).2⟩
      simp [he,h]
  rw [←support (p := bias H r) (bits V) (fun S _ => eqn S)]
  rw [agree_on (bias H r) (fun _ => r) (tags false univ) (by
    rintro ⟨v,j⟩ hv; obtain ⟨_,rfl⟩ := (in_tags ..).mp hv; rfl) _ f (by
    rintro ⟨v,j⟩ hv S
    have hj : j=true := by cases j <;> simp_all
    subst j; rw [eqn,eqn]
    have eqc : chosen H (insert (v,true) S) = chosen H S := by
      ext u; simp [chosen,Finset.disjoint_insert_right]
    rw [eqc])]
  change avg (fun _ => r) (bits V) f ≤ _
  push_cast at HH
  dsimp only [f]; linarith

theorem independent (H : V → Finset V) (S : Finset (V×Bool)) :
    ∀ u ∈ chosen H S, ∀ v ∈ chosen H S, v ∉ H u := by
  intro u hu v hv hn
  exact Finset.disjoint_left.mp (mem_filter.mp hu).2.2
    ((in_tags ..).mpr ⟨hn,rfl⟩) (mem_filter.mp hv).2.1

theorem separated (H : V → Finset V) (S : Finset (V×Bool)) :
    ∀ u ∈ free H ∅ S, ∀ v ∈ chosen H S, v ∉ H u := by
  intro u hu v hv hn
  exact Finset.disjoint_left.mp (mem_filter.mp hu).2.2
    ((in_tags ..).mpr ⟨mem_sdiff.mpr ⟨mem_insert_of_mem hn,notMem_empty _⟩,rfl⟩) (mem_filter.mp hv).2.1

#print axioms miss_chosen
end RoundHits

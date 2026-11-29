import Iteration
import Mathlib.Algebra.Group.Pointwise.Finset.Basic

open Finset RoundStep
open scoped Pointwise
namespace ExactSum
variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

def graph (T : Finset G) (x : G) : Finset G := univ.filter (fun y => x ≠ y ∧ x+y ∈ T)
def safe (T : Finset G) : Finset G := univ.filter (fun x => x+x ∉ T)
def edge (g x : G) : Finset G := {x,g-x}
def good (T : Finset G) (g : G) : Finset G :=
  univ.filter (fun x => x ≠ g-x ∧ x ∈ safe T ∧ g-x ∈ safe T)
def pairs (T : Finset G) (g : G) : Finset (Finset G) := (good T g).image (edge g)

omit [Fintype G] in
private theorem same_edge {g x y : G} (hy : y ∈ edge g x) : edge g y = edge g x := by
  simp only [edge,mem_insert,mem_singleton] at hy
  rcases hy with rfl | rfl
  · rfl
  · ext v
    simp [edge,or_comm]

private theorem many (T : Finset G) (g : G) (inj : Function.Injective (fun x : G => x+x)) :
    Fintype.card G ≤ 1 + 2*T.card + 2*(pairs T g).card := by
  let F := univ.filter (fun x : G => x=g-x)
  let U := univ.filter (fun x : G => x+x ∈ T)
  let R := univ.filter (fun x : G => (g-x)+(g-x) ∈ T)
  have hF : F.card ≤ 1 := card_le_one.mpr (by
    intro x hx y hy
    apply inj
    have hx' := (mem_filter.mp hx).2
    have hy' := (mem_filter.mp hy).2
    change x=g-x at hx'
    change y=g-y at hy'
    exact (eq_sub_iff_add_eq.mp hx').trans (eq_sub_iff_add_eq.mp hy').symm)
  have hU : U.card ≤ T.card := card_le_card_of_injOn (fun x => x+x)
    (fun x hx => (mem_filter.mp hx).2) inj.injOn
  have hR : R.card ≤ T.card := card_le_card_of_injOn (fun x => (g-x)+(g-x))
    (fun x hx => (mem_filter.mp hx).2) (fun x _ y _ h => sub_right_inj.mp (inj h))
  have contain : (univ : Finset G) ⊆ ((F ∪ U) ∪ R) ∪ good T g := by
    intro x _
    by_cases h : x = g-x
    · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨mem_univ _,h⟩)))
    by_cases h' : x+x ∈ T
    · exact mem_union_left _ (mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,h'⟩)))
    by_cases h'' : (g-x)+(g-x) ∈ T
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,h''⟩))
    exact mem_union_right _ (by simp [good,safe,h,h',h''])
  have hs : good T g ⊆ (pairs T g).biUnion id := by
    intro x hx
    exact mem_biUnion.mpr ⟨edge g x,mem_image_of_mem _ hx,mem_insert_self ..⟩
  have max2 : ∀ P ∈ pairs T g, P.card ≤ 2 := by
    rintro P hp
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hp
    exact (card_insert_le ..).trans (by simp)
  have bound := (card_le_card hs).trans (card_biUnion_le (s := pairs T g) (t := id))
  have HH := sum_le_sum max2
  simp [sum_const] at HH
  have all := card_le_card contain
  rw [card_univ] at all
  have := card_union_le ((F ∪ U) ∪ R) (good T g)
  have := card_union_le (F ∪ U) R
  have := card_union_le F U
  simp only [id_eq] at bound
  omega

/-- A finite sufficient criterion for realizing an exact complement by a self-sumset.
The numerical schedule is independent of the group and of the forbidden set. -/
theorem of_schedule (T : Finset G) (inj : Function.Injective (fun x : G => x+x))
    (C : ℕ) (corr : ∀ h : G, h ≠ 0 → (T.filter (fun x => x+h ∈ T)).card ≤ C)
    (k : ℕ) (D z u r a ε β : ℕ → ℝ)
    (B : ∀ i < k, Budget C (D i) (D (i+1)) (z i) (z (i+1)) (u i) (u (i+1))
      (r i) (a i) (ε i) (β i) (Fintype.card G))
    (finish : u k < 1) (initial : (T.card:ℝ) ≤ D 0)
    (reserve : 2*z 0 + 1 + 2*T.card ≤ Fintype.card G)
    (requests : (Fintype.card G:ℝ) ≤ u 0) :
    ∃ A : Finset G, A + A = Tᶜ := by
  classical
  let H := graph T
  let E := pairs T
  have adj {x y : G} : y ∈ H x ↔ x ≠ y ∧ x+y ∈ T := by simp [H,graph]
  have symm (x y : G) : x ∈ H y ↔ y ∈ H x := by rw [adj,adj,add_comm,ne_comm]
  have cg (x y : G) (ne : x ≠ y) : (H x ∩ H y).card ≤ C := by
    apply le_trans _ (corr (y-x) (sub_ne_zero.mpr ne.symm))
    apply card_le_card_of_injOn (fun v => x+v)
    · intro v hv
      obtain ⟨hx,hy⟩ := mem_inter.mp hv
      exact mem_filter.mpr ⟨(adj.mp hx).2,(by simpa [add_comm,add_left_comm,add_assoc,sub_eq_add_neg] using (adj.mp hy).2)⟩
    · exact (add_right_injective x).injOn
  have dg (v : G) : ((H v).card:ℝ) ≤ D 0 := by
    apply le_trans _ initial
    exact_mod_cast (card_le_card_of_injOn (fun y => v+y)
      (fun y (hy : y ∈ H v) => (adj.mp hy).2) (add_right_injective v).injOn : (H v).card ≤ T.card)
  have large (g : G) : z 0 ≤ ((E g).card:ℝ) := by
    have hh := many T g inj
    have hh' : (Fintype.card G:ℝ) ≤ 1+2*T.card+2*(E g).card := by exact_mod_cast hh
    linarith
  have cnt (g : G) (P : Finset G) (hP : P ∈ E g) : P.card = 2 := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hP
    simp [edge,(mem_filter.mp hx).2.1]
  have mat (g : G) (P : Finset G) (hP : P ∈ E g) (Q : Finset G) (hQ : Q ∈ E g) (hne : P ≠ Q) : Disjoint P Q := by
    obtain ⟨x,_,rfl⟩ := mem_image.mp hP
    obtain ⟨y,_,rfl⟩ := mem_image.mp hQ
    exact disjoint_left.mpr (fun v hv hw => hne ((same_edge hv).symm.trans (same_edge hw)))
  have none (g : G) (hg : g ∈ Tᶜ) (P : Finset G) (hp : P ∈ E g) (x : G) (hx : x ∈ P) (y : G) (hy : y ∈ P) : y ∉ H x := by
    obtain ⟨v,_,rfl⟩ := mem_image.mp hp
    rw [←same_edge hx] at hy
    simp only [edge,mem_insert,mem_singleton] at hy
    rcases hy with rfl | rfl
    · simp [adj]
    · simp [adj,mem_compl.mp hg]
  obtain ⟨A,hA,hit⟩ := Nibble.iterate C (Fintype.card G) D z u r a ε β k B finish le_rfl k 0
    (by omega) H Tᶜ E symm cg (fun g _ => cnt g) (fun g _ => mat g) none dg (fun g _ => large g)
    (by exact_mod_cast (card_le_univ (Tᶜ))) ((Nat.cast_le.mpr (card_le_univ (Tᶜ))).trans requests)
  refine ⟨A ∩ safe T,?_⟩
  ext g
  constructor
  · intro hg
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_add.mp hg
    by_cases eq : x=y
    · subst y; exact mem_compl.mpr (mem_filter.mp (mem_inter.mp hx).2).2
    · exact mem_compl.mpr (fun bad => hA x (mem_inter.mp hx).1 y (mem_inter.mp hy).1 (adj.mpr ⟨eq,bad⟩))
  · intro hg
    obtain ⟨P,hP,hPA⟩ := hit g hg
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hP
    obtain ⟨_,hv₁,hv₂⟩ := (mem_filter.mp hv).2
    exact mem_add.mpr ⟨v,mem_inter.mpr ⟨hPA (mem_insert_self ..),hv₁⟩,
      g-v,mem_inter.mpr ⟨hPA (mem_insert_of_mem (mem_singleton_self _)),hv₂⟩,by simp⟩

#print axioms of_schedule
end ExactSum

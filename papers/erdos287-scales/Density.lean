import PrimeWindow

open Finset
namespace EgyptianWindow
noncomputable section
def initialSet (P : ℕ → Prop) (N : ℕ) : Finset ℕ := by classical exact (range N).filter P
theorem in_initial {P : ℕ → Prop} {N n : ℕ} : n ∈ initialSet P N ↔ n < N ∧ P n := by
  classical
  simp [initialSet]
/-- Positive upper Banach density, with the starting index allowed to vary. -/
def Dense (P : ℕ → Prop) := ∃ d : ℕ, 0 < d ∧ ∀ X : ℕ, ∃ N ≥ X, ∃ L : ℕ, N ≤ d*(initialSet (fun n => P (L+n)) N).card
/-- Zero upper Banach density. The threshold is uniform in the starting index. -/
def Sparse (P : ℕ → Prop) := ∀ d : ℕ, ∃ X : ℕ, ∀ N ≥ X, ∀ L : ℕ, d*(initialSet (fun n => P (L+n)) N).card < N

theorem sparse_iff {P : ℕ → Prop} : Sparse P ↔ ¬ Dense P := by
  classical
  constructor
  · rintro h ⟨d,_,hd⟩
    obtain ⟨X,hX⟩ := h d
    obtain ⟨N,hn,L,hn'⟩ := hd X
    exact (not_lt_of_ge hn') (hX N hn L)
  · intro h d
    by_cases hd : d=0
    · exact ⟨1,fun N hn _ => by simpa [hd] using (show 0 < N by omega)⟩
    · by_contra! no
      apply h
      exact ⟨d,Nat.pos_of_ne_zero hd,fun X => by simpa using no X⟩

theorem dense_mono {P Q : ℕ → Prop} (inc : ∀ n, P n → Q n) (h : Dense P) : Dense Q := by
  classical
  obtain ⟨d,hd,h⟩ := h
  refine ⟨d,hd,fun X => ?_⟩
  obtain ⟨N,hX,L,hN⟩ := h X
  exact ⟨N,hX,L,hN.trans (Nat.mul_le_mul_left d (card_le_card
    (fun x hx => mem_filter.mpr ⟨(mem_filter.mp hx).1,inc (L+x) (mem_filter.mp hx).2⟩ :
      initialSet (fun n => P (L+n)) N ⊆ initialSet (fun n => Q (L+n)) N)))⟩

theorem sparse_union {P Q : ℕ → Prop} (hP : Sparse P) (hQ : Sparse Q) :
    Sparse (fun n => P n ∨ Q n) := by
  classical
  intro d
  obtain ⟨X,hX⟩ := hP (2*d)
  obtain ⟨Y,hY⟩ := hQ (2*d)
  refine ⟨max X Y,fun N hN L => ?_⟩
  have eqn : initialSet (fun n => P (L+n) ∨ Q (L+n)) N = initialSet (fun n => P (L+n)) N ∪ initialSet (fun n => Q (L+n)) N := by ext; simp [initialSet,and_or_left]
  rw [eqn]
  have hh := Nat.mul_le_mul_left d (card_union_le (initialSet (fun n => P (L+n)) N) (initialSet (fun n => Q (L+n)) N))
  have h₁ := hX N ((le_max_left ..).trans hN) L
  have h₂ := hY N ((le_max_right ..).trans hN) L
  rw [Nat.mul_add] at hh
  rw [Nat.mul_assoc] at h₁ h₂
  omega

theorem sparse_exists {F : Finset ℕ} {P : ℕ → ℕ → Prop} (h : ∀ i ∈ F, Sparse (P i)) :
    Sparse (fun n => ∃ i ∈ F, P i n) := by
  classical
  induction F using Finset.induction_on with
  | empty => intro d; exact ⟨1,fun N hN _ => by simpa [initialSet] using (show 0 < N by omega)⟩
  | @insert x F hF ih =>
    simpa only [mem_insert,exists_eq_or_imp] using sparse_union (h x (mem_insert_self ..))
      (ih (fun i hi => h i (mem_insert_of_mem hi)))

/-- A set of positive upper density has arbitrarily large recurrent shifts
of positive upper density. The estimate uses only counts in finite intervals with arbitrary starting index. -/
theorem dense_shift {P : ℕ → Prop} (rich : Dense P) (H₀ : ℕ) :
    ∃ h ≥ H₀, Dense (fun n => P n ∧ P (n+h)) := by
  classical
  obtain ⟨d,hd,hr⟩ := rich
  let H := H₀+1
  let K := 4*d*H
  let C (n : ℕ) := ∃ h ∈ Icc H K, P n ∧ P (n+h)
  by_contra! no
  have rare : Sparse C := sparse_exists (fun h hh => sparse_iff.mpr (no h (by
    have := (mem_Icc.mp hh).1; dsimp [H] at this; omega)))
  obtain ⟨X,hX⟩ := rare (2*d)
  obtain ⟨N,hn,L,hn'⟩ := hr (X+4*d*H+1)
  let F := (initialSet (fun n => P (L+n)) N).filter (fun n => ¬ C (L+n))
  have Hpos : 0 < H := Nat.succ_pos _
  have KK : 0 < K := by dsimp [K]; positivity
  have subs : initialSet (fun n => P (L+n)) N ⊆ F ∪ initialSet (fun n => C (L+n)) N := by
    intro n hh
    by_cases h : C (L+n)
    · exact mem_union_right _ (in_initial.mpr ⟨(in_initial.mp hh).1,h⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨hh,h⟩)
  have fcap : F.card ≤ (N/K+1)*H := by
    let dest := (range (N/K+1)) ×ˢ (range H)
    have map (n : ℕ) (hnF : n ∈ F) : (n/K,n%H) ∈ dest := by
      have lt := mem_range.mp (mem_filter.mp (mem_filter.mp hnF).1).1
      exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right lt.le)),
        mem_range.mpr (Nat.mod_lt _ Hpos)⟩
    have cmp (x y : ℕ) (hx : x ∈ F) (hy : y ∈ F) (eq₁ : x/K=y/K) (eq₂ : x%H=y%H) : ¬ x<y := by
      intro lt
      have hgap : H ≤ y-x := by
        have xd := Nat.div_add_mod x H
        have yd := Nat.div_add_mod y H
        have dl : x/H < y/H := by
          by_contra! h
          have := Nat.mul_le_mul_left H h; omega
        have mul := Nat.mul_le_mul_left H dl
        rw [Nat.mul_succ] at mul
        omega
      have kgap : y-x ≤ K := by
        have xd := Nat.div_add_mod x K
        have yd := Nat.div_add_mod y K
        rw [eq₁] at xd
        have := Nat.mod_lt y KK
        omega
      apply (mem_filter.mp hx).2
      exact ⟨y-x,mem_Icc.mpr ⟨hgap,kgap⟩,(mem_filter.mp (mem_filter.mp hx).1).2,by
        simpa [Nat.add_assoc,Nat.add_sub_of_le lt.le] using (mem_filter.mp (mem_filter.mp hy).1).2⟩
    have card := card_le_card_of_injOn (fun n => (n/K,n%H)) map (by
      intro x hx y hy he
      have e := Prod.mk.inj he
      have := cmp x y hx hy e.1 e.2
      have := cmp y x hy hx e.1.symm e.2.symm
      omega)
    simpa [dest] using card
  have badcount := hX N (by omega) L
  have full := (card_le_card subs).trans (card_union_le F (initialSet (fun n => C (L+n)) N))
  have total := hn'.trans (Nat.mul_le_mul_left d full)
  rw [Nat.mul_add] at total
  have count := Nat.mul_le_mul_left (4*d) fcap
  have divle := Nat.div_mul_le_self N K
  have eqn : 4*d*((N/K+1)*H) = N/K*K+4*d*H := by dsimp only [K]; ring
  rw [eqn,Nat.mul_assoc] at count
  rw [Nat.mul_assoc] at badcount
  omega

#print axioms dense_shift
end
end EgyptianWindow

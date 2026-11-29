import Lean

/-!
# Two-distance colorings of integer graphs with steps r, s, and r+s

The two main theorems are `Triangular.classification` (coprime generators)
and `Triangular.originalFamily` (the published question with r = 1).
Both use arbitrary colorings on all integers and assert attainment and minimality.

`Lower` develops the seven-color obstruction.
`Triangular` defines the distance-two relation, constructs eight-color
multipliers, and proves the exact chromatic number.
-/


/-!
The seven-color lower bound for the square of the integer distance graph
with generators `r, s, r + s`. The convolution is computed in lattice
coordinates before the projection `(i,j) ↦ i*r + j*s`.
-/

namespace Lower

/-- Forward steps of the square when `0 < r < s`. -/
def squareSteps (r s : Int) : List Int :=
  [r, 2*r, s-r, s, s+r, s+2*r, 2*s, 2*s+r, 2*s+2*r]

/-- It suffices to check the forward steps of the undirected graph. -/
def SquareProper (r s : Int) {k : Nat} (c : Int → Fin k) : Prop :=
  ∀ x d, d ∈ squareSteps r s → c x ≠ c (x+d)

def steps (a : Int) : List Int := squareSteps 1 a

def Proper (a : Int) {k : Nat} (c : Int → Fin k) : Prop := SquareProper 1 a c

/-- Colors on a closed neighborhood in the original distance graph. -/
def starColors {α : Type} (r s : Int) (c : Int → α) (x : Int) : List α :=
  [c (x-r-s), c (x-s), c (x-r), c x, c (x+r), c (x+s), c (x+r+s)]

/-- Each seven-vertex star uses seven different colors. -/
def Rainbow {k : Nat} (r s : Int) (c : Int → Fin k) : Prop :=
  ∀ x, (starColors r s c x).Nodup

private abbrev Offset := Int × Int

private def star : List Offset :=
  [(-1,-1), (0,-1), (-1,0), (0,0), (1,0), (0,1), (1,1)]

private def forward : List Offset :=
  [(1,0), (2,0), (-1,1), (0,1), (1,1), (2,1), (0,2), (1,2), (2,2)]

private def project (r s : Int) (p : Offset) : Int := p.1*r + p.2*s

private def offsetAdd (p q : Offset) : Offset := (p.1+q.1, p.2+q.2)

private def offsetSub (p q : Offset) : Offset := (p.1-q.1, p.2-q.2)

private theorem project_add (r s : Int) (p q : Offset) :
    project r s (offsetAdd p q) = project r s p + project r s q := by
  simp only [project, offsetAdd, Int.add_mul]
  ac_rfl

private theorem project_sub (r s : Int) (p q : Offset) :
    project r s (offsetSub q p) = project r s q - project r s p := by
  simp only [project, offsetSub, Int.sub_mul]
  omega

private theorem forward_project (r s : Int) :
    forward.map (project r s) = squareSteps r s := by
  simp [forward, project, squareSteps, Int.sub_eq_add_neg, Int.add_comm]

private theorem star_project {α : Type} (r s : Int) (c : Int → α) (x : Int) :
    star.map (fun p => c (x + project r s p)) = starColors r s c x := by
  simp [star, project, starColors, Int.sub_eq_add_neg, Int.add_assoc]

/-- The closed star is a clique in the square. -/
theorem rainbow_of_proper {r s : Int} {k : Nat} {c : Int → Fin k}
    (hc : SquareProper r s c) : Rainbow r s c := by
  intro x
  rw [← star_project, List.Nodup, List.pairwise_map]
  have pairs : star.Pairwise (fun p q => offsetSub q p ∈ forward) := by decide
  apply pairs.imp
  intro p q hpq
  have hm := List.mem_map_of_mem (f := project r s) hpq
  rw [forward_project] at hm
  have hn := hc (x + project r s p) _ hm
  rwa [project_sub, show x + project r s p + (project r s q - project r s p) =
    x + project r s q by omega] at hn

private theorem length_le_of_nodup_subset {α : Type} [BEq α] [LawfulBEq α]
    {l t : List α} (hn : l.Nodup) (hs : l ⊆ t) : l.length ≤ t.length := by
  induction l generalizing t with
  | nil => simp
  | cons a l ih =>
    have ha : a ∈ t := hs (by simp)
    have htail : l ⊆ t.erase a := by
      intro b hb
      have hab : b ≠ a := by
        intro h
        exact (List.nodup_cons.mp hn).1 (h ▸ hb)
      exact (List.mem_erase_of_ne hab).2 (hs (by simp [hb]))
    have hlen := ih (List.nodup_cons.mp hn).2 htail
    rw [List.length_erase_of_mem ha] at hlen
    have := List.length_pos_of_mem ha
    simp only [List.length_cons]
    omega

private theorem fin_vals_nodup {k : Nat} {l : List (Fin k)} (h : l.Nodup) :
    (l.map Fin.val).Nodup := by
  rw [List.Nodup, List.pairwise_map]
  exact h.imp (fun hne he => hne (Fin.ext he))

/-- A list of pairwise distinct finite colors fits in its palette. -/
theorem distinct_bound {k : Nat} {l : List (Fin k)} (h : l.Nodup) : l.length ≤ k := by
  have hs : l.map Fin.val ⊆ List.range k := by
    intro n hn
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hn
    exact List.mem_range.mpr i.isLt
  simpa using length_le_of_nodup_subset (fin_vals_nodup h) hs

theorem clique_lower {r s : Int} {k : Nat} {c : Int → Fin k}
    (hc : Rainbow r s c) : 7 ≤ k :=
  distinct_bound (hc 0)

theorem square_seven_le {r s : Int} {k : Nat} {c : Int → Fin k}
    (hc : SquareProper r s c) : 7 ≤ k :=
  clique_lower (rainbow_of_proper hc)

theorem seven_le {a : Int} {k : Nat} {c : Int → Fin k} (hc : Proper a c) :
    7 ≤ k := square_seven_le hc

private theorem star_has_color {r s : Int} {c : Int → Fin 7}
    (hc : Rainbow r s c) (x : Int) (i : Fin 7) : i ∈ starColors r s c x := by
  apply Decidable.byContradiction
  intro hi
  have hs : (starColors r s c x).map Fin.val ⊆ (List.range 7).erase i.val := by
    intro n hn
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hn
    apply (List.mem_erase_of_ne _).2 (List.mem_range.mpr j.isLt)
    exact fun h => hi (Fin.ext h ▸ hj)
  have hlen := length_le_of_nodup_subset (fin_vals_nodup (hc x)) hs
  rw [List.length_erase_of_mem (List.mem_range.mpr i.isLt)] at hlen
  simp [starColors] at hlen

private def indicator {α : Type} [DecidableEq α] (i j : α) : Int :=
  if i = j then 1 else 0

private theorem indicator_sum_zero {α : Type} [DecidableEq α] (i : α)
    {l : List α} (h : i ∉ l) : (l.map (indicator i)).sum = 0 := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    simp only [List.mem_cons, not_or] at h
    simp [indicator, h.1, ih h.2]

private theorem indicator_sum_one {α : Type} [DecidableEq α] (i : α)
    {l : List α} (hn : l.Nodup) (hm : i ∈ l) : (l.map (indicator i)).sum = 1 := by
  induction l with
  | nil => simp at hm
  | cons j l ih =>
    rcases List.mem_cons.mp hm with rfl | ht
    · simp [indicator, indicator_sum_zero i (List.nodup_cons.mp hn).1]
    · have hne : i ≠ j := fun e => (List.nodup_cons.mp hn).1 (e ▸ ht)
      simp [indicator, hne, ih (List.nodup_cons.mp hn).2 ht]

private abbrev Stencil := List (Offset × Int)

private def evaluate (f : Offset → Int) : Stencil → Int
  | [] => 0
  | (p,m) :: l => m * f p + evaluate f l

private def before (p q : Offset) : Bool :=
  p.1 < q.1 || (p.1 == q.1 && p.2 < q.2)

-- Translating a lexicographically ordered stencil preserves its order.
-- Merge the lists and add coefficients at matching offsets.
private def mergeHead (e : Offset × Int) (l : Stencil) (mergeTail : Stencil → Stencil) :
    Stencil → Stencil
  | [] => e :: l
  | q :: t =>
    if e.1 = q.1 then (e.1,e.2+q.2) :: mergeTail t
    else if before e.1 q.1 then e :: mergeTail (q :: t)
    else q :: mergeHead e l mergeTail t

private def combine : Stencil → Stencil → Stencil
  | [], t => t
  | e :: l, t => mergeHead e l (combine l) t

private def translate (p : Offset) (l : Stencil) : Stencil :=
  l.map (fun (q,n) => (offsetAdd p q, n))

private def convolve (l : Stencil) : List Offset → Stencil
  | [] => []
  | p :: ps => combine (translate p l) (convolve l ps)

private def power : Nat → Stencil
  | 0 => [((0,0),1)]
  | n+1 => convolve (power n) star

private theorem evaluate_combine (f : Offset → Int) (l t : Stencil) :
    evaluate f (combine l t) = evaluate f l + evaluate f t := by
  induction l generalizing t with
  | nil => simp [combine, evaluate]
  | cons e l ih =>
    obtain ⟨p,m⟩ := e
    induction t with
    | nil => simp [combine, mergeHead, evaluate]
    | cons e t iht =>
      obtain ⟨q,n⟩ := e
      by_cases h : p = q
      · subst q
        simp [combine, mergeHead, evaluate, ih, Int.add_mul]
        omega
      · by_cases hb : before p q
        · have ht := ih ((q,n) :: t)
          simp [combine, mergeHead, h, hb, evaluate, ht, Int.add_assoc]
        · simp [combine, mergeHead, h, hb, evaluate] at iht ⊢
          omega

private theorem evaluate_translate (f : Offset → Int) (p : Offset) (l : Stencil) :
    evaluate f (translate p l) = evaluate (fun q => f (offsetAdd p q)) l := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    obtain ⟨q,n⟩ := e
    simp [translate, evaluate] at ih ⊢
    rw [ih]

private theorem evaluate_convolve (f : Offset → Int) (l : Stencil) (ps : List Offset) :
    evaluate f (convolve l ps) =
      (ps.map (fun p => evaluate (fun q => f (offsetAdd p q)) l)).sum := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp [convolve, evaluate_combine, evaluate_translate, ih]

private theorem evaluate_power_const (r s : Int) (f : Int → Int)
    (hf : ∀ x, (star.map (fun p => f (x + project r s p))).sum = 1) :
    ∀ (n : Nat) (x : Int),
      evaluate (fun p => f (x + project r s p)) (power (n+1)) = 7^n := by
  intro n
  induction n with
  | zero =>
    intro x
    simpa [power, evaluate_convolve, evaluate, project_add, project] using hf x
  | succ n ih =>
    intro x
    rw [power, evaluate_convolve]
    have ht (p : Offset) :
        evaluate (fun q => f (x + project r s (offsetAdd p q))) (power (n+1)) =
          7^n := by
      simpa only [project_add, ← Int.add_assoc] using ih (x + project r s p)
    simp only [ht, star, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Int.pow_succ]
    omega

/-- Reduce the coefficients modulo seven and discard zeros. -/
private def modSeven : Stencil → Stencil
  | [] => []
  | (p,m) :: l =>
    if m % 7 = 0 then modSeven l else (p,m % 7) :: modSeven l

private theorem evaluate_modSeven (f : Offset → Int) (l : Stencil) :
    evaluate f (modSeven l) % 7 = evaluate f l % 7 := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    obtain ⟨p,m⟩ := e
    have hm : ((m % 7) * f p) % 7 = (m * f p) % 7 := by
      rw [Int.mul_emod (m % 7), Int.emod_emod, ← Int.mul_emod]
    by_cases h : m % 7 = 0
    · simp only [modSeven, h, if_pos, evaluate, ih]
      rw [Int.add_emod]
      simp [← hm, h]
    · simp only [modSeven, h, if_false, evaluate]
      rw [Int.add_emod ((m % 7) * f p), Int.add_emod (m * f p), hm, ih]

private theorem evaluate_perm (f : Offset → Int) {l t : Stencil} (h : l.Perm t) :
    evaluate f l = evaluate f t := by
  induction h with
  | nil => rfl
  | cons e _ ih =>
    obtain ⟨p,m⟩ := e
    simp [evaluate, ih]
  | swap e₁ e₂ l =>
    obtain ⟨p,m⟩ := e₁
    obtain ⟨q,n⟩ := e₂
    simp only [evaluate]
    omega
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private def dilate (p : Offset) : Offset := (7*p.1, 7*p.2)

-- The seventh convolution has exactly the seven pure shifts modulo seven.
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private theorem seventh_mod :
    (modSeven (power 7)).Perm (star.map (fun p => (dilate p, 1))) := by
  decide +kernel

private theorem evaluate_ones (f : Offset → Int) (ps : List Offset) :
    evaluate f (ps.map (fun p => (dilate p, 1))) =
      (ps.map (fun p => f (dilate p))).sum := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp [evaluate, ih]

private theorem dilated_sum_mod_zero (r s : Int) (f : Int → Int)
    (hf : ∀ x, (star.map (fun p => f (x + project r s p))).sum = 1) (x : Int) :
    (star.map (fun p => f (x + project r s (dilate p)))).sum % 7 = 0 := by
  have h := evaluate_power_const r s f hf 6 x
  have hm := evaluate_modSeven (fun p => f (x + project r s p)) (power 7)
  rw [evaluate_perm _ seventh_mod, evaluate_ones, h] at hm
  exact hm

/-- A rainbow seven-star coloring is invariant under both scaled generators.
For the indicator of the color at `x`, the star operator sends the indicator
to the constant one. Its seventh power gives `7^6` everywhere. Modulo seven
that power is the dilated star sum. This sum contains the center and hence
lies between one and seven, so it must be seven. -/
theorem seven_shift {r s : Int} {c : Int → Fin 7}
    (hc : Rainbow r s c) (x : Int) : c (x + 7*r) = c x ∧ c (x + 7*s) = c x := by
  let f := fun y => indicator (c x) (c y)
  have hf (y : Int) : (star.map (fun p => f (y + project r s p))).sum = 1 := by
    change (star.map (indicator (c x) ∘ fun p => c (y + project r s p))).sum = 1
    rw [← List.map_map, star_project]
    exact indicator_sum_one _ (hc y) (star_has_color hc y (c x))
  have h := dilated_sum_mod_zero r s f hf x
  have hb (y : Int) : 0 ≤ f y ∧ f y ≤ 1 := by
    dsimp [f, indicator]
    split <;> omega
  have hx : f x = 1 := by simp [f, indicator]
  simp [star, dilate, project, Int.add_assoc] at h
  have h₁ := hb (x + (-7*r + -7*s))
  have h₂ := hb (x + -7*s)
  have h₃ := hb (x + -7*r)
  have h₄ := hb (x + 7*r)
  have h₅ := hb (x + 7*s)
  have h₆ := hb (x + (7*r + 7*s))
  have hv : f (x + 7*r) = 1 ∧ f (x + 7*s) = 1 := by omega
  simpa [f, indicator, eq_comm (a := c x)] using hv

private theorem period_multiple {α : Type} {c : Int → α} {d : Int}
    (h : ∀ x, c (x+d) = c x) (n x : Int) : c (x+n*d) = c x := by
  have nonnegative (m : Nat) (y : Int) : c (y + (m : Int)*d) = c y := by
    induction m with
    | zero => simp
    | succ m ih =>
      simpa [Int.natCast_succ, Int.add_mul, Int.add_assoc] using
        (h (y + (m : Int)*d)).trans ih
  cases n with
  | ofNat m => exact nonnegative m x
  | negSucc m =>
    have hp := nonnegative (m+1) (x + Int.negSucc m*d)
    have he : x + Int.negSucc m*d + ((m+1 : Nat) : Int)*d = x := by
      simp only [Int.negSucc_eq, Int.natCast_succ, Int.neg_mul]
      omega
    rw [he] at hp
    exact hp.symm

/-- A Bézout identity turns both scaled generator periods into period seven. -/
theorem seven_periodic_of_bezout {r s u v : Int} {c : Int → Fin 7}
    (hc : Rainbow r s c) (h : u*r + v*s = 1) (x : Int) : c (x+7) = c x := by
  have hr := period_multiple (fun y => (seven_shift hc y).1) u x
  have hs := period_multiple (fun y => (seven_shift hc y).2) v (x+u*(7*r))
  have he : x+u*(7*r)+v*(7*s) = x+7 := by
    rw [show u*(7*r) = 7*(u*r) by ac_rfl, show v*(7*s) = 7*(v*s) by ac_rfl]
    rw [Int.add_assoc, ← Int.mul_add, h, Int.mul_one]
  rw [he] at hs
  exact hs.trans hr

private theorem nat_bezout (m n : Nat) :
    ∃ u v : Int, u*(m : Int) + v*(n : Int) = (m.gcd n : Int) := by
  by_cases hm : m = 0
  · subst m
    exact ⟨0, 1, by simp⟩
  · obtain ⟨u,v,huv⟩ := nat_bezout (n % m) m
    refine ⟨v-u*(n/m : Nat), u, ?_⟩
    rw [Nat.gcd_rec m n, ← huv, Int.ofNat_emod, Int.ofNat_ediv, Int.emod_def]
    simp only [Int.sub_mul, Int.mul_sub, ← Int.mul_assoc]
    rw [show u * ((n : Int) / m) * m = u * m * ((n : Int) / m) by ac_rfl]
    omega
termination_by m
decreasing_by exact Nat.mod_lt _ (Nat.pos_of_ne_zero hm)

theorem seven_periodic_of_coprime {r s : Int} {c : Int → Fin 7}
    (hr : 0 ≤ r) (hs : 0 ≤ s) (hg : Int.gcd r s = 1)
    (hc : Rainbow r s c) (x : Int) : c (x+7) = c x := by
  obtain ⟨u,v,huv⟩ := nat_bezout r.natAbs s.natAbs
  rw [Int.natAbs_of_nonneg hr, Int.natAbs_of_nonneg hs, ← Int.gcd, hg] at huv
  exact seven_periodic_of_bezout hc huv x

theorem seven_periodic {a : Int} {c : Int → Fin 7} (hc : Proper a c) (x : Int) :
    c (x+7) = c x := by
  exact seven_periodic_of_bezout (u := 1) (v := 0) (rainbow_of_proper hc) (by simp) x

private abbrev SevenResidues (r s : Int) : Prop :=
  r % 7 ≠ 0 ∧ (s % 7 = (2*r) % 7 ∨ s % 7 = (4*r) % 7)

private def starResidues (r s : Int) : List Int :=
  starColors r s (fun x => x % 7) 0

private def stepResidues (r s : Int) : List Int :=
  (squareSteps r s).map (fun d => d % 7)

private theorem mul_mod_input (u v : Int) : (u * (v % 7)) % 7 = (u * v) % 7 := by
  rw [Int.mul_emod u (v % 7), Int.emod_emod, ← Int.mul_emod]

private theorem project_mod (r s : Int) (p : Offset) :
    project (r % 7) (s % 7) p % 7 = project r s p % 7 := by
  unfold project
  rw [Int.add_emod (p.1 * (r % 7)), Int.add_emod (p.1*r),
    mul_mod_input, mul_mod_input]

private theorem starResidues_mod (r s : Int) :
    starResidues (r % 7) (s % 7) = starResidues r s := by
  simp only [starResidues, ← star_project, Int.zero_add]
  exact List.map_congr_left (fun p _ => project_mod r s p)

private theorem stepResidues_mod (r s : Int) :
    stepResidues (r % 7) (s % 7) = stepResidues r s := by
  simp only [stepResidues, ← forward_project, List.map_map, Function.comp_def]
  exact List.map_congr_left (fun p _ => project_mod r s p)

-- Only the two input residues matter, so all three tests are finite.
private theorem finite_residue_check : ∀ i j : Fin 7,
    let r : Int := i.val
    let s : Int := j.val
    (0 ∉ stepResidues r s ↔ SevenResidues r s) ∧
    ((starResidues r s).Nodup ↔ SevenResidues r s) ∧
    ((starResidues r s).Perm [0,1,2,3,4,5,6] ↔ SevenResidues r s) := by
  decide

private theorem residue_check (r s : Int) :
    (0 ∉ stepResidues r s ↔ SevenResidues r s) ∧
    ((starResidues r s).Nodup ↔ SevenResidues r s) ∧
    ((starResidues r s).Perm [0,1,2,3,4,5,6] ↔ SevenResidues r s) := by
  let i : Fin 7 := ⟨(r % 7).toNat, by omega⟩
  let j : Fin 7 := ⟨(s % 7).toNat, by omega⟩
  have hi : (i.val : Int) = r % 7 := Int.toNat_of_nonneg (by omega)
  have hj : (j.val : Int) = s % 7 := Int.toNat_of_nonneg (by omega)
  have h := finite_residue_check i j
  dsimp only at h
  rw [hi, hj, stepResidues_mod, starResidues_mod] at h
  simpa only [SevenResidues, Int.emod_emod, mul_mod_input] using h

private theorem residues_distinct_of_period {r s : Int} {c : Int → Fin 7}
    (hc : Rainbow r s c) (hp : ∀ x, c (x+7) = c x) : (starResidues r s).Nodup := by
  have reduce (x : Int) : c x = c (x % 7) := by
    have h := period_multiple hp (x / 7) (x % 7)
    rwa [Int.emod_add_ediv'] at h
  have hn := hc 0
  rw [← star_project, List.Nodup, List.pairwise_map] at hn
  rw [starResidues, ← star_project, List.Nodup, List.pairwise_map]
  apply hn.imp
  intro p q hne he
  exact hne ((reduce _).trans ((congrArg c he).trans (reduce _).symm))

/-- In a periodic rainbow coloring the seven vertices realize all residues. -/
theorem seven_star_residues {r s : Int} {c : Int → Fin 7}
    (hc : Rainbow r s c) (hp : ∀ x, c (x+7) = c x) :
    (starColors r s (fun x => x % 7) 0).Perm [0,1,2,3,4,5,6] := by
  have h := residue_check r s
  exact h.2.2.mpr (h.2.1.mp (residues_distinct_of_period hc hp))

private theorem residues_of_period {r s : Int} {c : Int → Fin 7}
    (hc : Rainbow r s c) (hp : ∀ x, c (x+7) = c x) : SevenResidues r s :=
  (residue_check r s).2.1.mp (residues_distinct_of_period hc hp)

private theorem proper_of_residues {r s : Int} (h : SevenResidues r s) :
    ∃ c : Int → Fin 7, SquareProper r s c := by
  refine ⟨fun x => ⟨(x % 7).toNat, by omega⟩, ?_⟩
  intro x d hd he
  have hm := congrArg (fun i : Fin 7 => (i.val : Int)) he
  change ((x % 7).toNat : Int) = (((x+d) % 7).toNat : Int) at hm
  have hz : d % 7 = 0 := by omega
  exact (residue_check r s).1.mpr h
    (List.mem_map.mpr ⟨d, hd, hz⟩)

/-- The seven-color characterization for nonnegative coprime integer generators. -/
theorem seven_iff_of_coprime {r s : Int} (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hg : Int.gcd r s = 1) :
    (∃ c : Int → Fin 7, SquareProper r s c) ↔
      r % 7 ≠ 0 ∧ (s % 7 = (2*r) % 7 ∨ s % 7 = (4*r) % 7) := by
  change (∃ c : Int → Fin 7, SquareProper r s c) ↔ SevenResidues r s
  refine ⟨?_, proper_of_residues⟩
  intro ⟨c,hc⟩
  have hrainbow := rainbow_of_proper hc
  exact residues_of_period hrainbow (seven_periodic_of_coprime hr hs hg hrainbow)

theorem seven_iff {a : Int} :
    (∃ c : Int → Fin 7, Proper a c) ↔ a % 7 = 2 ∨ a % 7 = 4 := by
  constructor
  · intro ⟨c,hc⟩
    have h := residues_of_period (rainbow_of_proper hc) (seven_periodic hc)
    simpa [SevenResidues] using h
  · intro h
    exact proper_of_residues (r := 1) (s := a) (by simpa [SevenResidues] using h)

end Lower



/-! Two-distance colorings of the integer graph with steps r, s and r+s. -/
namespace Triangular

def differences (r s : Int) : List Int :=
  [r,s,r+s,2*r,2*s,2*(r+s),s-r,s+2*r,2*s+r]

def Proper (r s : Int) {k : Nat} (f : Int → Fin k) : Prop :=
  ∀ x d, d ∈ differences r s → f x ≠ f (x+d)

def Colorable (r s : Int) (k : Nat) : Prop := ∃ f : Int → Fin k, Proper r s f

/-- Each move is an edge of the original graph, or a stay to pad a shorter walk. -/
def moves (r s : Int) := [0,r,-r,s,-s,r+s,-(r+s)]
def withinTwo (r s x y : Int) : Prop :=
  ∃ u ∈ moves r s, ∃ v ∈ moves r s, y = x+u+v

theorem gaps_iff {r s x y : Int} (hr : 0 < r) (hrs : r < s) :
    (withinTwo r s x y ∧ x ≠ y) ↔
    (y-x ∈ differences r s ∨ x-y ∈ differences r s) := by
  simp [withinTwo,moves,differences]
  omega

theorem proper_iff {r s : Int} {k : Nat} {f : Int → Fin k}
    (hr : 0 < r) (hrs : r < s) : Proper r s f ↔
    ∀ x y, x ≠ y → withinTwo r s x y → f x ≠ f y := by
  constructor
  · intro h x y hn hw
    rcases (gaps_iff hr hrs).mp ⟨hw,hn⟩ with h₁|h₂
    · simpa only [show x+(y-x)=y by omega] using h x _ h₁
    · exact Ne.symm (by simpa only [show y+(x-y)=x by omega] using h y _ h₂)
  · intro h x d hd
    have hh : (x+d-x) ∈ differences r s := by simpa only [show x+d-x = d by omega] using hd
    have := (gaps_iff hr hrs).mpr (Or.inl hh)
    exact h _ _ this.2 this.1

def sector (k : Nat) (hk : 0 < k) (m b x : Int) : Fin k :=
  ⟨((m*x/b) % (k:Int)).toNat, by
    have := Int.emod_lt_of_pos (m*x/b) (show (0:Int) < k by omega)
    omega⟩

/-- An increment in the closed interval from one to k-1 sector widths
cannot preserve a sector, including when one endpoint is a boundary. -/
private theorem sector_separates {k : Nat} (hk : 0 < k) {m b x d q v : Int}
    (hb : 0 < b) (he : m*d = (q*(k:Int))*b + v)
    (lo : b ≤ v) (hi : v ≤ ((k:Int)-1)*b) :
    sector k hk m b x ≠ sector k hk m b (x+d) := by
  intro h
  have hval := congrArg Fin.val h
  simp only [sector] at hval
  have bne : b ≠ 0 := by omega
  have klo := Int.ediv_le_ediv hb (show m*x+1*b ≤ m*x+v by omega)
  have khi := Int.ediv_le_ediv hb (show m*x+v ≤ m*x+((k:Int)-1)*b by omega)
  rw [Int.add_mul_ediv_right _ _ bne] at klo khi
  rw [Int.mul_add, he, show m*x+(q*(k:Int)*b+v) = (m*x+v)+q*(k:Int)*b by omega,
    Int.add_mul_ediv_right _ _ bne, Int.add_mul_emod_self] at hval
  have kne : (k:Int) ≠ 0 := by omega
  have hn₁ := Int.emod_nonneg (m*x/b) kne
  have hn₂ := Int.emod_nonneg ((m*x+v)/b) kne
  have heq : (m*x/b)%(k:Int) = ((m*x+v)/b)%(k:Int) := by omega
  have h₁ := Int.emod_add_ediv' (m*x/b) (k:Int)
  have h₂ := Int.emod_add_ediv' ((m*x+v)/b) (k:Int)
  by_cases hd : ((m*x+v)/b)/(k:Int) ≤ (m*x/b)/(k:Int)
  · have := Int.mul_le_mul_of_nonneg_right hd (show (0:Int) ≤ k by omega)
    omega
  · have := Int.mul_le_mul_of_nonneg_right
      (show (m*x/b)/(k:Int)+1 ≤ ((m*x+v)/b)/(k:Int) by omega) (show (0:Int) ≤ k by omega)
    rw [Int.add_mul, Int.one_mul] at this
    omega

private theorem bezout (a b : Nat) :
    ∃ u v : Int, u*(a:Int)+v*(b:Int) = (Nat.gcd a b : Int) := by
  induction a,b using Nat.gcd.induction with
  | H0 b => exact ⟨0,1,by simp⟩
  | H1 a b _ ih =>
    obtain ⟨u,v,he⟩ := ih
    refine ⟨v-u*((b:Int)/(a:Int)),u,?_⟩
    rw [Nat.gcd_rec]
    rw [← he]
    have h := congrArg (u * ·) (Int.emod_add_ediv' (b:Int) (a:Int))
    simp only [Int.mul_add, ← Int.mul_assoc] at h
    simp only [Int.ofNat_emod, Int.sub_mul]
    change u*((b:Int) % (a:Int)) + u*((b:Int)/(a:Int))*(a:Int) = u*(b:Int) at h
    omega

private def cert (b m : Int) (ds : List Int) : Bool :=
  ds.all fun d => decide (b ≤ m*d%(8*b) ∧ m*d%(8*b) ≤ 7*b)

private theorem useCert {b m r s : Int} (hb : 0 < b)
    (h : cert b m (differences r s) = true) : Colorable r s 8 := by
  refine ⟨sector 8 (by decide) m b, ?_⟩
  intro x d hd
  have ht := List.all_eq_true.mp h d hd
  simp only [decide_eq_true_eq] at ht
  apply sector_separates (k:=8) (q:=m*d/(8*b)) (v:=m*d%(8*b)) (by decide) hb _ ht.1 ht.2
  simpa [Int.mul_assoc] using (Int.ediv_add_emod' (m*d) (8*b)).symm

/- The local triangular-lattice character has numerators R and b.
Here 2b ≤ R ≤ 5b/2, and all nine differences miss the zero sector. -/
private theorem largeCert {r s m R u v : Int} (hs : 0 < s)
    (hR : 2*s ≤ R) (hR' : 2*R ≤ 5*s)
    (hr : m*r = u*(8*s)+R) (ht : m*s = v*(8*s)+s) :
    cert s m (differences r s) = true := by
  apply List.all_eq_true.mpr
  intro d hd
  simp only [decide_eq_true_eq]
  have red (q w : Int) (lo : s ≤ w) (hi : w ≤ 7*s) :
      s ≤ (q*(8*s)+w)%(8*s) ∧ (q*(8*s)+w)%(8*s) ≤ 7*s := by
    rw [Int.add_comm, Int.add_mul_emod_self, Int.emod_eq_of_lt (by omega) (by omega)]
    exact ⟨lo,hi⟩
  simp only [differences,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with h|h|h|h|h|h|h|h|h <;> subst d
  · rw [hr]; exact red _ _ (by omega) (by omega)
  · rw [ht]; exact red _ _ (by omega) (by omega)
  · rw [Int.mul_add,hr,ht]
    have := red (u+v) (R+s) (by omega) (by omega)
    rw [Int.add_mul] at this; simpa only [Int.add_assoc,Int.add_comm,Int.add_left_comm] using this
  · rw [Int.mul_left_comm,hr]
    have := red (2*u) (2*R) (by omega) (by omega)
    simpa only [Int.mul_add,Int.mul_assoc] using this
  · rw [Int.mul_left_comm,ht]
    have := red (2*v) (2*s) (by omega) (by omega)
    simpa only [Int.mul_add,Int.mul_assoc] using this
  · rw [Int.mul_left_comm,Int.mul_add m,hr,ht]
    have := red (2*(u+v)) (2*(R+s)) (by omega) (by omega)
    simpa only [Int.mul_add,Int.add_mul,Int.mul_assoc,Int.add_assoc,Int.add_comm,Int.add_left_comm] using this
  · rw [Int.mul_sub,ht,hr]
    have := red (v-u-1) (8*s+s-R) (by omega) (by omega)
    have he : v*(8*s)+s-(u*(8*s)+R) = (v-u-1)*(8*s)+(8*s+s-R) := by
      simp only [Int.sub_mul,Int.one_mul]; omega
    rw [he]; exact this
  · rw [Int.mul_add,Int.mul_left_comm m,ht,hr]
    have := red (v+2*u) (s+2*R) (by omega) (by omega)
    simpa only [Int.mul_add,Int.add_mul,Int.mul_assoc,Int.add_assoc,Int.add_comm,Int.add_left_comm] using this
  · rw [Int.mul_add,Int.mul_left_comm m,ht,hr]
    have := red (2*v+u) (2*s+R) (by omega) (by omega)
    simpa only [Int.mul_add,Int.add_mul,Int.mul_assoc,Int.add_assoc,Int.add_comm,Int.add_left_comm] using this

theorem largeEight (r s : Nat) (hs : 14 ≤ s) (hc : Nat.gcd r s = 1) :
    Colorable (r:Int) (s:Int) 8 := by
  obtain ⟨u,v,bez⟩ := bezout r s
  rw [hc] at bez
  let R := 2*(s:Int) + ((r:Int)-2*(s:Int))%8
  let j := -(((r:Int)-2*(s:Int))/8)
  have hj : R = (r:Int)+8*j := by dsimp [R,j]; omega
  let m := 1+8*j*u
  have hr : m*(r:Int) = (-j*v)*(8*(s:Int))+R := by
    have h := congrArg (fun z : Int => (8*j)*z) bez
    simp only [Int.natCast_one,Int.mul_add, ← Int.mul_assoc,Int.mul_one] at h
    dsimp [m]; rw [hj]
    rw [Int.add_mul, Int.one_mul]
    simp only [Int.neg_mul,Int.mul_neg,Int.mul_assoc,Int.mul_left_comm,Int.mul_comm] at h ⊢
    omega
  have ht : m*(s:Int) = (j*u)*(8*(s:Int))+(s:Int) := by
    dsimp [m]
    rw [Int.add_mul,Int.one_mul]
    ac_rfl
  apply useCert (m:=m) (b:=(s:Int)) (by omega)
  apply largeCert (R:=R) (u:=-j*v) (v:=j*u) (by omega) _ _ hr ht
  all_goals dsimp [R]; omega

/-- For s < 14 only a finite collection of rational slopes is needed.
Each pair is (numerator, sector width); the circle has eight sectors. -/
private def smallSlopes : List (Int × Int) :=
  [(1,1),(23,20),(15,7),(19,7),(25,8),(41,11),(1,5),(7,5),(1,6),
   (9,7),(9,11),(41,13),(11,4),(17,7),(9,8),(43,11),(25,13)]

set_option maxRecDepth 4096 in
private theorem smallTable : ∀ r s : Fin 14, 0 < r.val → r.val < s.val →
    Nat.gcd r.val s.val = 1 → s.val ≠ 3 →
    smallSlopes.any (fun p => decide (0 < p.2) &&
      cert p.2 p.1 (differences (r.val:Int) (s.val:Int))) = true := by decide

/-- The uniform eight-color bound, independent of the sizes of the coprime steps. -/
theorem eightColors (r s : Nat) (hr : 0 < r) (hrs : r < s)
    (hc : Nat.gcd r s = 1) (he : s ≠ 3) : Colorable (r:Int) (s:Int) 8 := by
  by_cases hs : 14 ≤ s
  · exact largeEight r s hs hc
  have ht := smallTable ⟨r,by omega⟩ ⟨s,by omega⟩ hr hrs hc he
  obtain ⟨p,_,hp⟩ := List.any_eq_true.mp ht
  simp only [Bool.and_eq_true,decide_eq_true_eq] at hp
  exact useCert hp.1 hp.2

theorem residueColorable {r s : Int} {k : Nat} (hk : 0 < k)
    (h : ∀ d ∈ differences r s, d % (k:Int) ≠ 0) : Colorable r s k := by
  refine ⟨sector k hk 1 1,?_⟩
  intro x d hd
  have hz := h d hd
  have hn := Int.emod_nonneg d (show (k:Int) ≠ 0 by omega)
  have hl := Int.emod_lt_of_pos d (show (0:Int)<k by omega)
  apply sector_separates (k:=k) (q:=d/(k:Int)) (v:=d%(k:Int)) hk (by decide)
  · simpa using (Int.ediv_add_emod' d (k:Int)).symm
  · omega
  · simp; omega

def resonant (r s : Nat) : Prop := s%7=(2*r)%7 ∨ s%7=(4*r)%7
instance (r s : Nat) : Decidable (resonant r s) := by unfold resonant; infer_instance

theorem sevenColors {r s : Nat} (hn : r%7 ≠ 0) (h : resonant r s) :
    Colorable (r:Int) (s:Int) 7 := by
  apply residueColorable (by decide)
  intro d hd
  simp only [differences,List.mem_cons,List.not_mem_nil,or_false] at hd
  unfold resonant at h
  rcases hd with e|e|e|e|e|e|e|e|e <;> subst d <;> omega

/-- Small exceptional cylinders have the entire interval of gaps [1,8]. -/
theorem nineColors {r : Nat} (hr : r=1 ∨ r=2) : Colorable (r:Int) 3 9 := by
  apply residueColorable (by decide)
  rcases hr with h|h <;> subst r <;> intro d hd <;>
    simp [differences] at hd <;> omega

end Triangular

namespace Triangular

/-- The least number of colors as a function of the coprime generators. -/
def answer (r s : Nat) : Nat :=
  if s = 3 then 9 else if resonant r s then 7 else 8

private theorem asLower {r s : Int} {k : Nat} {f : Int → Fin k}
    (h : Proper r s f) : Lower.SquareProper r s f := by
  intro x d hd
  apply h
  simp [Lower.squareSteps] at hd
  simp [differences]
  omega

private def nineVertices : List Int := [0,1,2,3,4,5,6,7,8]

private theorem nineLower {r k : Nat} (hr : r=1 ∨ r=2)
    {f : Int → Fin k} (h : Proper (r:Int) 3 f) : 9 ≤ k := by
  have pairs : nineVertices.Pairwise (fun x y => y-x ∈ differences (r:Int) 3) := by
    rcases hr with he|he <;> subst r <;> decide
  have distinct : (nineVertices.map f).Nodup := by
    rw [List.Nodup, List.pairwise_map]
    apply pairs.imp
    intro x y hd
    simpa only [show x+(y-x)=y by omega] using h x _ hd
  simpa [nineVertices] using Lower.distinct_bound distinct

private theorem nonzeroSeven {r s : Nat} (hc : Nat.gcd r s = 1) (h : resonant r s) :
    r % 7 ≠ 0 := by
  intro hz
  unfold resonant at h
  have hs : s % 7 = 0 := by omega
  have hd := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero hz) (Nat.dvd_of_mod_eq_zero hs)
  rw [hc] at hd
  omega

private theorem leastColors (r s : Nat) (hr : 0 < r) (hrs : r < s) (hc : Nat.gcd r s = 1) :
    Colorable (r:Int) (s:Int) (answer r s) ∧
    ∀ k, Colorable (r:Int) (s:Int) k → answer r s ≤ k := by
  unfold answer
  by_cases he : s = 3
  · subst s
    have hr' : r=1 ∨ r=2 := by omega
    simp only [if_true]
    exact ⟨nineColors hr',fun _ ⟨_,h⟩ => nineLower hr' h⟩
  simp only [if_neg he]
  by_cases hres : resonant r s
  · simp only [if_pos hres]
    exact ⟨sevenColors (nonzeroSeven hc hres) hres,
      fun _ ⟨_,h⟩ => Lower.clique_lower (Lower.rainbow_of_proper (asLower h))⟩
  simp only [if_neg hres]
  refine ⟨eightColors r s hr hrs hc he, ?_⟩
  intro k ⟨f,h⟩
  have hlow := asLower h
  have hk := Lower.clique_lower (Lower.rainbow_of_proper hlow)
  by_cases hseven : k = 7
  · subst k
    have hg : Int.gcd (r:Int) (s:Int) = 1 := hc
    have h' := (Lower.seven_iff_of_coprime (r:=(r:Int)) (s:=(s:Int)) (by omega)
      (by omega) hg).mp ⟨f,hlow⟩
    unfold resonant at hres
    omega
  · omega

/-- A palette colors the graph square if every two distinct vertices joined by at
most two allowed moves have distinct colors. -/
def SquareColorable (r s : Int) (k : Nat) : Prop :=
  ∃ f : Int → Fin k, ∀ x y, x ≠ y → withinTwo r s x y → f x ≠ f y

/-- Exact chromatic number of the square for every pair of coprime positive
generators r < s. The first clause witnesses attainment, the second minimality. -/
theorem classification (r s : Nat) (hr : 0 < r) (hrs : r < s) (hc : Nat.gcd r s = 1) :
    SquareColorable (r:Int) (s:Int) (answer r s) ∧
    ∀ k, SquareColorable (r:Int) (s:Int) k → answer r s ≤ k := by
  have eqv (k : Nat) : Colorable (r:Int) (s:Int) k ↔ SquareColorable (r:Int) (s:Int) k :=
    exists_congr fun _ => proper_iff (by omega) (by omega)
  have h := leastColors r s hr hrs hc
  exact ⟨(eqv _).mp h.1, fun k hk => h.2 k ((eqv _).mpr hk)⟩

/-- The {1,a,a+1} problem of Benmedjdoub, Bouchemakh and Sopena. -/
theorem originalFamily (a : Nat) (ha : 2 ≤ a) :
    let n := if a = 3 then 9 else if a%7 = 2 ∨ a%7 = 4 then 7 else 8
    SquareColorable 1 (a:Int) n ∧ ∀ k, SquareColorable 1 (a:Int) k → n ≤ k := by
  simpa [answer,resonant] using classification 1 a (by decide) (by omega) (by simp)

end Triangular

#print axioms Triangular.classification
#print axioms Triangular.originalFamily

import Lean

/-! Log-concavity of disk cluster coefficients with one lamination.
Vertex zero is the source of the arc. The marked vertices on the far side
of the lamination form one interval in boundary order. -/
namespace DiskLamination

abbrev Seq := Int → Nat
def con (n : Nat) : Seq := fun i => if i = 0 then n else 0
def plus (a b : Seq) : Seq := fun i => a i + b i
def shift (a : Seq) : Seq := fun i => a (i-1)
def mix (u v : Nat) (a b : Seq) : Seq := fun i => u*a i+v*b i
def LC (a : Seq) := ∀ i, a (i-1) * a (i+1) ≤ a i * a i

/-- The two boundary values along a frontier crossed by the lamination. -/
inductive Mixed : Seq → Seq → Prop where
  | base (u v : Nat) : Mixed (con u) (con v)
  | near {a b} : Mixed a b → Mixed (plus a b) b
  | far  {a b} : Mixed a b → Mixed a (plus b (shift a))

/-- After the frontier leaves the lamination, only ordinary additions occur. -/
inductive Plain : Seq → Seq → Prop where
  | near {a b} : Mixed a b → Plain a b
  | far {a b} : Mixed a b → Plain b (shift a)
  | swap {a b} : Plain a b → Plain b a
  | left {a b} : Plain a b → Plain (plus a b) b
  | right {a b} : Plain a b → Plain a (plus a b)

private theorem plus_comm (a b : Seq) : plus a b = plus b a := by
  funext i
  exact Nat.add_comm _ _

private theorem con_plus (u v : Nat) : plus (con u) (con v) = con (u+v) := by
  funext i
  by_cases h : i=0 <;> simp [con,plus,h]

/-- Relative to the far-side boundary interval, labels are before (0),
inside (1), or after (2). -/
def zone (start stop i : Nat) : Nat :=
  if i < start then 0 else if i ≤ stop then 1 else 2

private theorem zone_mono {start stop i j : Nat} (h : i ≤ j) :
    zone start stop i ≤ zone start stop j := by
  unfold zone
  (repeat' split) <;> omega

/-- Normalized Ptolemy after specializing the three sides of a triangle
of the initial triangulation to 1. The two frontier values are source arcs. -/
def newValue (l m r : Nat) (a b : Seq) : Seq :=
  if m = 1 ∧ l ≠ 1 ∧ r = 1 then plus b (shift a)
  else if m = 1 ∧ l = 1 ∧ r ≠ 1 then plus a (shift b)
  else plus a b

private def Inv (l r : Nat) (a b : Seq) : Prop :=
  if l = r then Plain a b
  else if l = 1 then Mixed b a
  else if r = 1 then Mixed a b
  else ∃ u v, a = con u ∧ b = con v

private theorem inv_base (l r u v : Nat) : Inv l r (con u) (con v) := by
  unfold Inv
  split
  · exact Plain.near (.base u v)
  split
  · exact Mixed.base v u
  split
  · exact Mixed.base u v
  exact ⟨u,v,rfl,rfl⟩

private theorem inv_split {l m r : Nat} {a b : Seq}
    (h : Inv l r a b) (hl : l ≤ m) (hr : m ≤ r) (ht : r ≤ 2) :
    let c := newValue l m r a b
    Inv l m a c ∧ Inv m r c b := by
  have hl' : l=0 ∨ l=1 ∨ l=2 := by omega
  have hm' : m=0 ∨ m=1 ∨ m=2 := by omega
  have hr' : r=0 ∨ r=1 ∨ r=2 := by omega
  rcases hl' with h₁|h₁|h₁ <;> subst l <;>
    rcases hm' with h₂|h₂|h₂ <;> subst m <;>
    rcases hr' with h₃|h₃|h₃ <;> subst r <;> try omega
  all_goals simp [Inv,newValue] at h ⊢
  all_goals first
    | exact ⟨h.right,h.left⟩
    | exact ⟨(Plain.near h).right, h.near⟩
    | exact ⟨h.far, (Plain.far h).right.swap⟩
    | exact ⟨(Plain.far h).right, h.far⟩
    | rw [plus_comm a b]; exact ⟨h.near,(Plain.near h).right.swap⟩
    | obtain ⟨⟨u,rfl⟩,⟨v,rfl⟩⟩ := h
      rw [con_plus]
      first
        | exact ⟨Plain.near (.base _ _),⟨⟨_,rfl⟩,⟨_,rfl⟩⟩⟩
        | exact ⟨⟨⟨_,rfl⟩,⟨_,rfl⟩⟩,Plain.near (.base _ _)⟩
        | exact ⟨Mixed.base _ _,Mixed.base _ _⟩

/-- A polygon triangulation is rooted on its base edge. Each inner node
selects the third vertex strictly between its endpoints in boundary order. -/
inductive Tri : Nat → Nat → Type where
  | edge (l : Nat) : Tri l (l+1)
  | node {l k r : Nat} (lk : l < k) (kr : k < r) (left : Tri l k) (right : Tri k r) : Tri l r

/-- The rooted polygon algorithm starts with the zero source-to-itself
value and the unit boundary edge. Nodes propagate Ptolemy to all vertices. -/
def value (start stop target : Nat) {l r : Nat} (t : Tri l r) (a b : Seq) : Seq :=
  match t with
  | .edge l => if target ≤ l then a else b
  | @Tri.node l k r _ _ left right =>
    let c := newValue (zone start stop l) (zone start stop k) (zone start stop r) a b
    if target ≤ k then value start stop target left a c else value start stop target right c b

def clusterCoeffs {n : Nat} (t : Tri 0 n) (start stop target : Nat) : Seq :=
  value start stop target t (con 0) (con 1)

abbrev Mat := Int → Int → Nat
def TN2 (M : Mat) : Prop := ∀ r s i j, r ≤ s → i ≤ j →
  M r j*M s i ≤ M r i*M s j

private def hurwitz (a b : Seq) : Mat := fun r i =>
  if r%2=0 then a (i-r/2) else b (i-r/2)

private theorem rowPair {M : Mat} (h : TN2 M) (u v : Int → Nat) :
    TN2 (fun r i => u r*M r i + v r*M (r+1) i) := by
  intro r s i j hrs hij
  by_cases he : r=s
  · subst s; exact Nat.le_of_eq (Nat.mul_comm _ _)
  have t₁ := Nat.mul_le_mul_left (u r*u s) (h r s i j hrs hij)
  have t₂ := Nat.mul_le_mul_left (u r*v s) (h r (s+1) i j (by omega) hij)
  have t₃ := Nat.mul_le_mul_left (v r*u s) (h (r+1) s i j (by omega) hij)
  have t₄ := Nat.mul_le_mul_left (v r*v s) (h (r+1) (s+1) i j (by omega) hij)
  simp only [Nat.add_mul,Nat.mul_add]
  simp only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] at t₁ t₂ t₃ t₄ ⊢
  omega

private theorem tn_base (u v : Nat) : TN2 (hurwitz (con u) (con v)) := by
  intro r s i j hrs hij
  by_cases he : i=j
  · subst j; exact Nat.le_refl _
  have hz : j-r/2 ≠ 0 ∨ i-s/2 ≠ 0 := by omega
  rcases hz with h|h <;> simp [hurwitz, con,h] <;> split <;> simp

private theorem tn_even {a b : Seq} (h : TN2 (hurwitz a b)) (u v : Nat) :
    TN2 (hurwitz (mix u v a b) b) := by
  have h' := rowPair h (fun r => if r%2=0 then u else 1) (fun r => if r%2=0 then v else 0)
  have e : hurwitz (mix u v a b) b = fun r i => (if r%2=0 then u else 1)*hurwitz a b r i + (if r%2=0 then v else 0)*hurwitz a b (r+1) i := by
    funext r i
    by_cases hr : r%2=0
    · have hn : (r+1)%2 ≠ 0 := by omega
      have hd : (r+1)/2 = r/2 := by omega
      simp [hurwitz,mix,hr,hn,hd]
    · simp [hurwitz,hr]
  exact e.symm ▸ h'

private theorem tn_odd {a b : Seq} (h : TN2 (hurwitz a b)) (u v : Nat) :
    TN2 (hurwitz a (mix u v b (shift a))) := by
  have h' := rowPair h (fun r => if r%2=0 then 1 else u) (fun r => if r%2=0 then 0 else v)
  have e : hurwitz a (mix u v b (shift a)) = fun r i => (if r%2=0 then 1 else u)*hurwitz a b r i + (if r%2=0 then 0 else v)*hurwitz a b (r+1) i := by
    funext r i
    by_cases hr : r%2=0
    · simp [hurwitz,hr]
    · have hn : (r+1)%2=0 := by omega
      have hd : i-(r+1)/2 = (i-r/2)-1 := by omega
      simp [hurwitz,mix,shift,hr,hn,hd]
  exact e.symm ▸ h'

private theorem mix11 (a b : Seq) : mix 1 1 a b = plus a b := by
  funext i; simp [mix,plus]

private theorem mixed_tn {a b : Seq} (h : Mixed a b) : TN2 (hurwitz a b) := by
  induction h with
  | base u v => exact tn_base u v
  | near _ ih => simpa only [mix11] using tn_even ih 1 1
  | far _ ih => simpa only [mix11] using tn_odd ih 1 1

private theorem extractLC {a b : Seq} (h : TN2 (hurwitz a b)) : LC a ∧ LC b := by
  constructor
  · intro i
    have hh := h 0 2 i (i+1) (by decide) (by omega)
    simpa [hurwitz,Nat.mul_comm] using hh
  · intro i
    have hh := h 1 3 i (i+1) (by decide) (by omega)
    simpa [hurwitz,Nat.mul_comm] using hh

private def Compatible (a b : Seq) := ∀ u v, LC (mix u v a b)

private theorem plain_compat {a b : Seq} (h : Plain a b) : Compatible a b := by
  induction h with
  | near hm => exact fun u v => (extractLC (tn_even (mixed_tn hm) u v)).1
  | far hm => exact fun u v => (extractLC (tn_odd (mixed_tn hm) u v)).2
  | swap _ ih =>
    intro u v; simpa only [LC,mix,Nat.add_comm] using ih v u
  | left _ ih =>
    intro u v; simpa only [LC,mix,plus,Nat.mul_add,Nat.add_mul,Nat.add_assoc] using ih u (u+v)
  | right _ ih =>
    intro u v; simpa only [LC,mix,plus,Nat.mul_add,Nat.add_mul,Nat.add_assoc] using ih (u+v) v

private theorem inv_lc {l r : Nat} {a b : Seq} (h : Inv l r a b) : LC a ∧ LC b := by
  unfold Inv at h
  split at h
  · have hc := plain_compat h
    exact ⟨by simpa [LC,mix] using hc 1 0, by simpa [LC,mix] using hc 0 1⟩
  split at h
  · exact (extractLC (mixed_tn h)).symm
  split at h
  · exact extractLC (mixed_tn h)
  obtain ⟨u,v,rfl,rfl⟩ := h
  exact extractLC (tn_base u v)

private theorem value_lc (start stop target : Nat) {l r : Nat} (t : Tri l r) (a b : Seq)
    (hv : Inv (zone start stop l) (zone start stop r) a b) :
    LC (value start stop target t a b) := by
  induction t generalizing a b with
  | edge l => simp only [value]; split <;> first | exact (inv_lc hv).1 | exact (inv_lc hv).2
  | @node l k r hl hr _ _ il ir =>
    have hi := inv_split (m:=zone start stop k) hv (zone_mono (by omega : l≤k))
      (zone_mono (by omega : k≤r)) (by unfold zone; (repeat' split) <;> omega)
    simp only [value]; split
    · exact il _ _ hi.1
    · exact ir _ _ hi.2

/-- The full coefficient sequence for every triangulation and every boundary
interval is log-concave, including the ordinary disk single-lamination range. -/
theorem disk_log_concave {n : Nat} (t : Tri 0 n) (start stop target : Nat) :
    LC (clusterCoeffs t start stop target) :=
  value_lc _ _ _ t _ _ (inv_base _ _ _ _)

end DiskLamination
#print axioms DiskLamination.disk_log_concave
namespace DiskLamination

/-- Coefficient of q^n in an ordinary product, extended by zero at negative degrees. -/
def product (a b : Seq) (n : Int) : Nat :=
  if n < 0 then 0 else ((List.range (n.toNat+1)).map fun i : Nat => a (i:Int) * b (n-i)).sum

def one : Seq := con 1
def nonnegDegrees (a : Seq) := ∀ i, i < 0 → a i = 0

private theorem sum_cat (l t : List Nat) : (l++t).sum = l.sum+t.sum := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [List.sum_cons,ih,Nat.add_assoc]

private theorem sum_zero (l : List Nat) (h : ∀ x ∈ l, x=0) : l.sum=0 := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp [List.sum_cons,h x (by simp),ih (fun y hy => h y (by simp [hy]))]

private theorem product_one_right {a : Seq} (ha : nonnegDegrees a) : product a one = a := by
  funext n
  by_cases hn : n < 0
  · simp [product,hn,ha n hn]
  rw [product,if_neg hn,List.range_succ,List.map_append,sum_cat]
  have hz : ((List.range n.toNat).map (fun i : Nat => a (i:Int)*one (n-i))).sum = 0 := by
    apply sum_zero
    intro x hx
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
    have := List.mem_range.mp hi
    have hne : n - (i:Int) ≠ 0 := by omega
    simp [one,con,hne]
  rw [hz]
  have he : (n.toNat : Int) = n := by omega
  simp [he,one,con]

def separated (start stop i j : Nat) : Nat :=
  if (zone start stop i = 1) = (zone start stop j = 1) then 0 else 1

/-- Exponent in the normalized Ptolemy term X(a,b) X(c,d).
The arguments (a,b,c,d) are in cyclic order. -/
def exponent (e : Nat → Nat → Nat) (a b c d : Nat) : Nat :=
  (e a c + e b d - (e a b + e c d)) / 2

def monomialTimes (v : Nat) (a : Seq) : Seq := fun i => a (i-(v:Int))

/-- One normalized exchange for cyclically ordered vertices (a,b,c,d). -/
def Ptolemy (n start stop : Nat) (X : Nat → Nat → Seq) : Prop :=
  let e := separated start stop
  ∀ a b c d, a < b → b < c → c < d → d ≤ n →
    product (X a c) (X b d) =
      plus (monomialTimes (exponent e a b c d) (product (X a b) (X c d)))
        (monomialTimes ((e a c+e b d-(e a d+e b c))/2) (product (X a d) (X b c)))

/-- All triangulation arcs and boundary edges have initial label one. -/
def Initial (X : Nat → Nat → Seq) {l r : Nat} : Tri l r → Prop
  | .edge l => X l (l+1) = one
  | @Tri.node l _ r _ _ left right => X l r = one ∧ Initial X left ∧ Initial X right

private theorem root_one {X : Nat → Nat → Seq} {l r : Nat} {t : Tri l r} (ht : Initial X t) :
    X l r = one := by
  cases t with
  | edge => exact ht
  | node => exact ht.1

private theorem mono_zero (a : Seq) : monomialTimes 0 a = a := by funext i; simp [monomialTimes]

private theorem mono_one (a : Seq) : monomialTimes 1 a = shift a := by rfl

private theorem exchange_step {n start stop l k r : Nat} (h0 : 0 < start) (hl : 0 < l)
    (hlk : l < k) (hkr : k < r) (hrn : r ≤ n) {X : Nat → Nat → Seq}
    (hX : Ptolemy n start stop X) (hD : ∀ i j, nonnegDegrees (X i j))
    (hlr : X l r = one) (hlk' : X l k = one) (hkr' : X k r = one) :
    X 0 k = newValue (zone start stop l) (zone start stop k) (zone start stop r) (X 0 l) (X 0 r) := by
  have hp := hX 0 l k r hl hlk hkr hrn
  rw [hlr,hlk',hkr',product_one_right (hD _ _),product_one_right (hD _ _),
    product_one_right (hD _ _)] at hp
  have h₁ := zone_mono (start:=start) (stop:=stop) (Nat.le_of_lt hlk)
  have h₂ := zone_mono (start:=start) (stop:=stop) (Nat.le_of_lt hkr)
  have h₃ : zone start stop r ≤ 2 := by unfold zone; (repeat' split) <;> omega
  have hz : zone start stop 0 = 0 := by simp [zone,h0]
  have hL : zone start stop l=0 ∨ zone start stop l=1 ∨ zone start stop l=2 := by omega
  have hM : zone start stop k=0 ∨ zone start stop k=1 ∨ zone start stop k=2 := by omega
  have hR : zone start stop r=0 ∨ zone start stop r=1 ∨ zone start stop r=2 := by omega
  rcases hL with hL|hL|hL <;> rcases hM with hM|hM|hM <;> rcases hR with hR|hR|hR <;> try omega
  all_goals simpa [exponent,separated,hz,hL,hM,hR,newValue,mono_zero,mono_one,plus_comm] using hp

private theorem at_source (m r : Nat) : newValue 0 m r (con 0) one = one := by
  unfold newValue
  simp only [Nat.zero_ne_one,ne_eq,not_false_eq_true,true_and,false_and,and_false,if_false]
  split <;> funext i <;> simp [one,con,shift,plus]

private theorem identify {n start stop : Nat} (h0 : 0 < start) {X : Nat → Nat → Seq}
    (hD : ∀ i j, nonnegDegrees (X i j)) (hX : Ptolemy n start stop X)
    (h00 : X 0 0 = con 0) {l r : Nat} (t : Tri l r)
    (ht : Initial X t) (hrn : r ≤ n) (target : Nat) (hl : l ≤ target) (hr : target ≤ r) :
    value start stop target t (X 0 l) (X 0 r) = X 0 target := by
  induction t with
  | edge l =>
    simp only [value]; split
    · rw [show target=l by omega]
    · rw [show target=l+1 by omega]
  | @node l k r hlk hkr left right il ir =>
    obtain ⟨hlr,hleft,hright⟩ := ht
    have ha := root_one hleft
    have hb := root_one hright
    have hc : X 0 k = newValue (zone start stop l) (zone start stop k) (zone start stop r) (X 0 l) (X 0 r) := by
      by_cases he : l=0
      · subst l
        rw [ha,h00,hlr,show zone start stop 0 = 0 by simp [zone,h0],at_source]
      · exact exchange_step h0 (by omega) hlk hkr hrn hX hD hlr ha hb
    simp only [value,← hc]; split
    · exact il hleft (by omega) hl (by omega)
    · exact ir hright hrn (by omega) hr

/-- Every normalized Ptolemy labeling of a marked disk has log-concave
one-lamination coefficients on every arc from vertex zero. Any marked
vertex can be chosen as zero by cyclically numbering the polygon. -/
theorem ptolemy_disk_log_concave {n start stop : Nat} (h0 : 0 < start)
    (t : Tri 0 n) (X : Nat → Nat → Seq) (hD : ∀ i j, nonnegDegrees (X i j))
    (h00 : X 0 0 = con 0) (ht : Initial X t) (hX : Ptolemy n start stop X)
    (target : Nat) (htarget : target ≤ n) : LC (X 0 target) := by
  have eqv := identify h0 hD hX h00 t ht (Nat.le_refl _) target (Nat.zero_le _) htarget
  rw [h00,root_one ht] at eqv
  rw [← eqv]
  exact disk_log_concave t start stop target

end DiskLamination
#print axioms DiskLamination.ptolemy_disk_log_concave
namespace DiskLamination

private theorem inv_plain {l r : Nat} {a b : Seq} (h : Inv l r a b) :
    Plain a b ∨ Plain b a := by
  unfold Inv at h
  split at h
  · exact Or.inl h
  split at h
  · exact Or.inr (.near h)
  split at h
  · exact Or.inl (.near h)
  obtain ⟨u,v,rfl,rfl⟩ := h
  exact Or.inl (.near (.base u v))

private theorem value_plain (start stop target : Nat) {l r : Nat} (t : Tri l r) (a b : Seq)
    (h : Inv (zone start stop l) (zone start stop r) a b) :
    ∃ c, Plain (value start stop target t a b) c := by
  induction t generalizing a b with
  | edge l =>
    have hp : Plain a b := (inv_plain h).elim id Plain.swap
    simp only [value]; split
    · exact ⟨_,hp⟩
    · exact ⟨_,hp.swap⟩
  | @node l k r hl hr _ _ il ir =>
    have hi := inv_split (m:=zone start stop k) h (zone_mono (by omega : l≤k))
      (zone_mono (by omega : k≤r)) (by unfold zone; (repeat' split) <;> omega)
    simp only [value]; split
    · exact il _ _ hi.1
    · exact ir _ _ hi.2

theorem cluster_plain {n : Nat} (t : Tri 0 n) (start stop target : Nat) :
    ∃ b, Plain (clusterCoeffs t start stop target) b :=
  value_plain _ _ _ t _ _ (inv_base _ _ _ _)

theorem ptolemy_identification {n start stop : Nat} (h0 : 0 < start)
    (t : Tri 0 n) (X : Nat → Nat → Seq) (hD : ∀ i j, nonnegDegrees (X i j))
    (h00 : X 0 0 = con 0) (ht : Initial X t) (hX : Ptolemy n start stop X)
    (target : Nat) (htarget : target ≤ n) : clusterCoeffs t start stop target = X 0 target := by
  have h := identify h0 hD hX h00 t ht (Nat.le_refl _) target (Nat.zero_le _) htarget
  rwa [h00, root_one ht] at h

private theorem value_pos {start stop target : Nat} (hs : 0 < start) (hj : 0 < target)
    {l r : Nat} (t : Tri l r) {a b : Seq} (ha : 0 < l → 0 < a 0) (hb : 0 < b 0) :
    0 < (value start stop target t a b) 0 := by
  induction t generalizing a b with
  | edge l => simp only [value]; split; exact ha (by omega); exact hb
  | @node l k r hl hr _ _ il ir =>
    have hc : 0 < newValue (zone start stop l) (zone start stop k) (zone start stop r) a b 0 := by
      unfold newValue
      split
      · simp only [plus]; omega
      split
      · rename_i hh
        have hp : l ≠ 0 := by intro he; subst l; simp [zone,hs] at hh
        have := ha (by omega)
        simp only [plus]; omega
      · simp only [plus]; omega
    simp only [value]; split
    · exact il ha hc
    · exact ir (fun _ => hc) hb

theorem cluster_constant_pos {n : Nat} (t : Tri 0 n) {start stop target : Nat}
    (hs : 0 < start) (hj : 0 < target) : 0 < clusterCoeffs t start stop target 0 :=
  value_pos hs hj t (by omega) (by decide)

end DiskLamination
namespace DiskLamination.Examples
private def octagon : Tri 0 7 :=
  (.node (k:=1) (by decide) (by decide) (.edge 0) (.node (k:=2) (by decide) (by decide) (.edge 1) (.node (k:=6) (by decide) (by decide) (.node (k:=5) (by decide) (by decide) (.node (k:=4) (by decide) (by decide) (.node (k:=3) (by decide) (by decide) (.edge 2) (.edge 3)) (.edge 4)) (.edge 5)) (.edge 6))))
theorem octagon_coefficients (i : Int) :
    clusterCoeffs octagon 1 4 3 i =
      if i=0 then 2 else if i=1 then 5 else if i=2 then 2 else 0 := by
  by_cases h0 : i=0
  · subst i; decide
  by_cases h1 : i=1
  · subst i; decide
  by_cases h2 : i=2
  · subst i; decide
  simp [octagon,clusterCoeffs,value,newValue,zone,plus,shift,con,h0,h1,h2]
  (repeat' split) <;> omega

private def dodecagon : Tri 0 11 :=
  (.node (k:=1) (by decide) (by decide) (.edge 0) (.node (k:=2) (by decide) (by decide) (.edge 1) (.node (k:=3) (by decide) (by decide) (.edge 2) (.node (k:=10) (by decide) (by decide) (.node (k:=4) (by decide) (by decide) (.edge 3) (.node (k:=9) (by decide) (by decide) (.node (k:=8) (by decide) (by decide) (.node (k:=5) (by decide) (by decide) (.edge 4) (.node (k:=6) (by decide) (by decide) (.edge 5) (.node (k:=7) (by decide) (by decide) (.edge 6) (.edge 7)))) (.edge 8)) (.edge 9))) (.edge 10)))))
theorem dodecagon_coefficients (i : Int) :
    clusterCoeffs dodecagon 1 6 7 i =
      if i=0 then 5 else if i=1 then 22 else if i=2 then 26 else if i=3 then 8 else 0 := by
  by_cases h0 : i=0
  · subst i; decide
  by_cases h1 : i=1
  · subst i; decide
  by_cases h2 : i=2
  · subst i; decide
  by_cases h3 : i=3
  · subst i; decide
  simp [dodecagon,clusterCoeffs,value,newValue,zone,plus,shift,con,h0,h1,h2,h3]
  (repeat' split) <;> omega

end DiskLamination.Examples

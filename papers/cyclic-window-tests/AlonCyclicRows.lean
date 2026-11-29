import AlonSpatial

open Finset Real AlonCoarseBound AlonProgressionTests AlonSpatial
open scoped Pointwise
namespace AlonCyclicRows

variable {p N w : ℕ} [NeZero p] [NeZero N]

def row (x : ZMod p) (d : (ZMod p)ˣ) (w : ℕ) (c : ZMod N) : ZMod p :=
  x + (4*w*c.val) • (d : ZMod p)

private def idx (z : ZMod N × Fin w) := 4*w*z.1.val + 2*w + z.2.val

omit [NeZero N] in
private theorem in_block (z : ZMod N × Fin w) :
    idx z < 4*w*(z.1.val+1) := by
  have h := z.2.isLt
  dsimp [idx]
  rw [Nat.mul_add]
  omega

private def grid (fit : 4*w*N ≤ p) (x : ZMod p) (d : (ZMod p)ˣ) :
    (ZMod N × Fin w) ↪ ZMod p where
  toFun z := x+x+(idx z) • (d : ZMod p)
  inj' := by
    intro a b h
    have hz (z : ZMod N × Fin w) : idx z < p :=
      (in_block z).trans_le ((Nat.mul_le_mul_left _ (ZMod.val_lt z.1)).trans fit)
    have hc : ((idx a : ℕ) : ZMod p) * (d : ZMod p) = ((idx b : ℕ) : ZMod p) * d :=
      by simpa only [nsmul_eq_mul,add_right_inj] using h
    have hcast := congrArg (fun t : ZMod p => t*(d⁻¹ : (ZMod p)ˣ)) hc
    simp only [mul_assoc,Units.mul_inv, mul_one] at hcast
    have eqn := congrArg ZMod.val hcast
    rw [ZMod.val_natCast_of_lt (hz a),ZMod.val_natCast_of_lt (hz b)] at eqn
    have lt {y z : ZMod N × Fin w} (hlt : y.1.val < z.1.val) : idx y < idx z :=
      (in_block y).trans_le ((Nat.mul_le_mul_left _ hlt).trans (by dsimp [idx]; omega))
    have he : a.1.val = b.1.val :=
      le_antisymm (le_of_not_gt (fun hh => (lt hh).ne eqn.symm))
        (le_of_not_gt (fun hh => (lt hh).ne eqn))
    apply Prod.ext (ZMod.val_injective _ he)
    apply Fin.ext
    dsimp [idx] at eqn
    rw [he] at eqn
    omega

omit [NeZero p] in
private theorem covered (fit : 4*w*N ≤ p) (A : Finset (ZMod p)) (B : Finset (ZMod N))
    (x : ZMod p) (d : (ZMod p)ˣ)
    (half : ∀ c ∈ B, 2*c.val < N)
    (dense : ∀ c ∈ B, (gaps A (row x d w c) d (4*w)).card ≤ w) :
    cells (grid fit x d) (B+B) ⊆ A+A := by
  intro y hy
  obtain ⟨⟨c,j⟩,hc,rfl⟩ := mem_map.mp hy
  obtain ⟨a,ha,b,hb,rfl⟩ := mem_add.mp (mem_product.mp hc).1
  have hab : a.val+b.val < N := by have := half a ha; have := half b hb; omega
  let C := B.image (row x d w)
  apply dense_rows A C (d : ZMod p) (4*w) w (by
    intro u hu; obtain ⟨v,hv,rfl⟩ := mem_image.mp hu; exact dense v hv)
  have hj := j.isLt
  have H : (2*w+j.val) • (d : ZMod p) ∈ middle (d : ZMod p) (4*w) w :=
    mem_image.mpr ⟨_,mem_filter.mpr ⟨mem_range.mpr (by omega),by omega⟩,rfl⟩
  refine mem_add.mpr ⟨_,mem_add.mpr ⟨_,mem_image_of_mem _ ha,_,mem_image_of_mem _ hb,rfl⟩,_,H,?_⟩
  change row x d w a + row x d w b + _ = x+x+(4*w*(a+b).val+2*w+j.val) • (d : ZMod p)
  rw [ZMod.val_add_of_lt hab]
  simp only [row,nsmul_eq_mul,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  ring

/-- All affine grids at the given width use the same forbidden set. Each
occupied row may omit up to a quarter of its sites. -/
theorem cyclic_dense_rows (fit : 4*w*N ≤ p) (hw : 0 < w) (U L : ℕ)
    (hU : 0 < U) (hL : 0 < L) (hlog : log (((4*p)^2:ℕ):ℝ) ≤ L) :
    ∃ F : Finset (ZMod p), F.card ≤ 2*⌈(p:ℝ)/((w:ℝ)*(U:ℝ)^2)⌉₊ ∧
      ∀ A : Finset (ZMod p), Disjoint F (A+A) →
      ∀ x : ZMod p, ∀ d : (ZMod p)ˣ, ∀ B : Finset (ZMod N),
        (∀ c ∈ B, 2*c.val < N) →
        (∀ c ∈ B, (gaps A (row x d w c) d (4*w)).card ≤ w) →
        B.card < limit U L := by
  classical
  by_cases hs : N < limit U L
  · refine ⟨∅,by simp,fun _ _ _ _ B _ _ => ?_⟩
    exact (show B.card ≤ N by simpa using card_le_univ B).trans_lt hs
  let I := (univ : Finset (ZMod p × (ZMod p)ˣ))
  let E := fun z : ZMod p × (ZMod p)ˣ => grid fit z.1 z.2
  have hcard : I.card ≤ p*p := by
    have H := Fintype.card_le_of_injective (Units.val : (ZMod p)ˣ → ZMod p) Units.val_injective
    simpa [I] using Nat.mul_le_mul_left p H
  have hp := NeZero.pos p
  have hN : N ≤ p := (Nat.le_mul_of_pos_left _ (by omega : 0 < 4*w)).trans fit
  have hb : 4*N ≤ (4*p)^2 := by nlinarith [Nat.mul_self_le_mul_self (show 1 ≤ p by omega)]
  have num : I.card*(limit U L+1) < ((4*p)^2)^2 := by
    have H := Nat.mul_le_mul hcard (show limit U L+1 ≤ p+1 by omega)
    have hp2 : 1 ≤ p^2 := Nat.one_le_pow _ _ (by omega)
    nlinarith [Nat.mul_le_mul_left (p^2) (show p ≤ p^2 by nlinarith), Nat.mul_self_le_mul_self hp2]
  let q : ℝ := 1/((w:ℝ)*(U:ℝ)^2)
  have den : 1/(U:ℝ)^2 ≤ q*w := by dsimp [q]; apply le_of_eq; field_simp
  obtain ⟨F,hF,HH⟩ := grid_bound I E U L _ _ hU hL hb hlog num q den
    (show q*Fintype.card (ZMod p) ≤ ⌈(p:ℝ)/((w:ℝ)*(U:ℝ)^2)⌉₊ by
      rw [ZMod.card,show q*(p:ℝ) = (p:ℝ)/((w:ℝ)*(U:ℝ)^2) by dsimp [q]; ring]
      exact Nat.le_ceil _)
  exact ⟨F,hF,fun A hd x d B hhalf hdense =>
    HH (x,d) (mem_univ _) B (hd.mono_right (covered fit A B x d hhalf hdense))⟩

#print axioms cyclic_dense_rows

def denseStarts (A : Finset (ZMod p)) (d : (ZMod p)ˣ) (w : ℕ) :=
  univ.filter fun a => (gaps A a d (4*w)).card ≤ w

/-- Count all starts, without an alignment restriction. The width and density
parameters are fixed; translations, directions and roots are simultaneous. -/
theorem all_starts (hw : 0 < w) (space : 8*w ≤ p) (U L : ℕ)
    (hU : 0 < U) (hL : 0 < L) (hlog : log (((4*p)^2:ℕ):ℝ) ≤ L) :
    ∃ F : Finset (ZMod p), F.card ≤ 2*⌈(p:ℝ)/((w:ℝ)*(U:ℝ)^2)⌉₊ ∧
      ∀ A : Finset (ZMod p), Disjoint F (A+A) → ∀ d : (ZMod p)ˣ,
        (denseStarts A d w).card < 16*w*limit U L := by
  classical
  let j := p/(8*w)
  have hj : 0 < j := Nat.div_pos space (by omega)
  haveI : NeZero (2*j) := ⟨by omega⟩
  have hfloor : (8*w)*j ≤ p := Nat.mul_div_le p _
  have fit : 4*w*(2*j) ≤ p := by nlinarith
  obtain ⟨F,hF,H⟩ := cyclic_dense_rows fit hw U L hU hL hlog
  refine ⟨F,hF,?_⟩
  intro A hd d
  let S := denseStarts A d w
  let emb : Fin j ↪ ZMod (2*j) :=
    ⟨fun i => (i.val:ZMod (2*j)),by
      intro a b he
      have eqn := congrArg ZMod.val he
      change (a.val:ZMod (2*j)).val = (b.val:ZMod (2*j)).val at eqn
      have ha := a.isLt; have hb := b.isLt
      rw [ZMod.val_natCast_of_lt (by omega),ZMod.val_natCast_of_lt (by omega)] at eqn
      exact Fin.ext eqn⟩
  let D := univ.map emb
  have half (c : ZMod (2*j)) (hc : c ∈ D) : 2*c.val < 2*j := by
    obtain ⟨a,_,rfl⟩ := mem_map.mp hc
    change 2*(a.val:ZMod (2*j)).val < 2*j
    have ha := a.isLt
    rw [ZMod.val_natCast_of_lt (by omega)]
    omega
  let good (x : ZMod p) := D.filter (fun c => row x d w c ∈ S)
  have each (x : ZMod p) : (good x).card < limit U L :=
    H A hd x d _ (fun c hc => half c (mem_filter.mp hc).1)
      (fun _ hc => (mem_filter.mp (mem_filter.mp hc).2).2)
  have count : (∑ x, (good x).card) = j*S.card := by
    calc
      _ = ∑ x : ZMod p, ∑ c ∈ D, if row x d w c ∈ S then 1 else 0 := by
        apply sum_congr rfl
        intro x _
        rw [←sum_filter]; simp [good]
      _ = ∑ c ∈ D, ∑ x : ZMod p, if row x d w c ∈ S then 1 else 0 := sum_comm
      _ = ∑ _c ∈ D, S.card := by
        apply sum_congr rfl
        intro c _
        have shift := Equiv.sum_comp (Equiv.addRight ((4*w*c.val) • (d:ZMod p)))
          (fun x => if x ∈ S then (1:ℕ) else 0)
        change (∑ x : ZMod p, if x+_ ∈ S then 1 else 0) = S.card
        rw [show (∑ x : ZMod p, if x+((4*w*c.val) • (d:ZMod p)) ∈ S then (1:ℕ) else 0)
              = ∑ x : ZMod p, if x ∈ S then (1:ℕ) else 0 from shift]
        simp
      _ = j*S.card := by simp [D]
  have countlt : j*S.card < p*limit U L := by
    rw [←count]
    have HH := sum_lt_sum_of_nonempty (s := (univ : Finset (ZMod p))) univ_nonempty
      (fun x _ => each x)
    simpa using HH
  have hp : p ≤ 16*w*j := by
    have hu := Nat.lt_mul_div_succ p (show 0 < 8*w by omega)
    change p < (8*w)*(j+1) at hu
    nlinarith [Nat.mul_le_mul_left (8*w) hj]
  have bound := countlt.trans_le (Nat.mul_le_mul_right (limit U L) hp)
  apply Nat.lt_of_mul_lt_mul_left (a := j)
  calc
    j*S.card < (16*w*j)*limit U L := bound
    _ = j*(16*w*limit U L) := by ring

#print axioms all_starts

/-- At a fixed admissible width, at most ceil(sqrt(p)) deleted residues
control every coprime direction and every root avoiding the deleted sums. -/
theorem square_root_windows (hp : 64 ≤ p) (hw : 0 < w) (hwidth : (w:ℝ) ≤ √(p:ℝ)) :
    ∃ F : Finset (ZMod p), F.card ≤ ⌈√(p:ℝ)⌉₊ ∧
      ∀ A : Finset (ZMod p), Disjoint F (A+A) → ∀ d : (ZMod p)ˣ,
        ((denseStarts A d w).card:ℝ) <
          884736 * √(p:ℝ) * √(√(p:ℝ)/(w:ℝ)) * (⌈log (((4*p)^2:ℕ):ℝ)⌉₊:ℝ)^2 := by
  let S := √(p:ℝ)
  let r := √(S/(w:ℝ))
  let U := ⌈2*r⌉₊
  let L := ⌈log (((4*p)^2:ℕ):ℝ)⌉₊
  have hwr : (0:ℝ) < w := by exact_mod_cast hw
  have hsq : S^2 = p := Real.sq_sqrt (by positivity)
  have h8 : (8:ℝ) ≤ S := by
    have hpr : (64:ℝ) ≤ p := by exact_mod_cast hp
    have hn : 0 ≤ S := Real.sqrt_nonneg _
    nlinarith
  have hspace : 8*w ≤ p := by
    change (w:ℝ) ≤ S at hwidth
    exact_mod_cast (show (8:ℝ)*w ≤ p by nlinarith [mul_le_mul_of_nonneg_right h8 (by linarith : 0 ≤ S)])
  have hr2 : r^2 = S/w := Real.sq_sqrt (by positivity)
  have hrr : r^2*w = S := by rw [hr2]; field_simp
  have hr : 1 ≤ r := by
    have h0 : 0 ≤ r := Real.sqrt_nonneg _
    have h1 : (1:ℝ) ≤ S/w := (one_le_div hwr).mpr hwidth
    nlinarith
  have hmin : 2*r ≤ U := Nat.le_ceil _
  have hmax : (U:ℝ) ≤ 3*r := by
    have H := Nat.ceil_lt_add_one (by linarith : 0 ≤ 2*r)
    dsimp only [U]
    linarith
  have hU : 0 < U := by
    exact_mod_cast (show (0:ℝ) < U by linarith)
  have hlarge : (1:ℝ) < (((4*p)^2:ℕ):ℝ) := by exact_mod_cast (show 1 < (4*p)^2 by nlinarith)
  have hL : 0 < L := Nat.ceil_pos.mpr (Real.log_pos hlarge)
  obtain ⟨F,hF,H⟩ := all_starts hw hspace U L hU hL (Nat.le_ceil _)
  refine ⟨F,?_,?_⟩
  · have hden : (4:ℝ)*S ≤ w*(U:ℝ)^2 := by
      have H' := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by linarith : 0 ≤ 2*r) hmin 2) hwr.le
      nlinarith
    have hz : (p:ℝ)/((w:ℝ)*(U:ℝ)^2) ≤ S/4 := by
      apply (div_le_iff₀ (by positivity)).mpr
      nlinarith [mul_le_mul_of_nonneg_left hden (show 0 ≤ S by linarith)]
    have hc := Nat.ceil_lt_add_one (by positivity : 0 ≤ (p:ℝ)/((w:ℝ)*(U:ℝ)^2))
    have cap : (F.card:ℝ) ≤ 2*(⌈(p:ℝ)/((w:ℝ)*(U:ℝ)^2)⌉₊:ℝ) := by exact_mod_cast hF
    have top : S ≤ ⌈S⌉₊ := Nat.le_ceil _
    exact_mod_cast (show (F.card:ℝ) ≤ ⌈S⌉₊ by linarith)
  · intro A hd d
    have HH := H A hd d
    have cap : ((denseStarts A d w).card:ℝ) <
        32768*(w:ℝ)*(U:ℝ)^3*(L:ℝ)^2 := by
      exact_mod_cast (show (denseStarts A d w).card < 32768*w*U^3*L^2 by
        simpa only [show 16*w*limit U L = 32768*w*U^3*L^2 by
          dsimp [limit,blockSize,height]; ring] using HH)
    have h3 := pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ U) hmax 3
    have hmass : (w:ℝ)*(U:ℝ)^3 ≤ 27*S*r := by
      calc
        _ ≤ w*(3*r)^3 := mul_le_mul_of_nonneg_left h3 hwr.le
        _ = 27*S*r := by rw [←hrr]; ring
    apply cap.trans_le
    change _ ≤ 884736*S*r*(L:ℝ)^2
    have H' := mul_le_mul_of_nonneg_right hmass (sq_nonneg (L:ℝ))
    linarith

#print axioms square_root_windows
end AlonCyclicRows

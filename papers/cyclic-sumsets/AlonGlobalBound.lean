import AlonFourier
import AlonHitting
import AlonTails
import Mathlib.Data.Nat.Choose.Bounds

open Finset Real
open scoped Pointwise
namespace AlonGlobalBound
variable {n : ℕ} [NeZero n]

private noncomputable def rect (n k : ℕ) [NeZero n] : Finset (Finset (ZMod n)) := by
  classical
  let C := (univ : Finset (ZMod n)).powersetCard k
  exact (C ×ˢ C).image (fun p => p.1+p.2)

private theorem rect_card (k : ℕ) : (rect n k).card ≤ (4*n)^(2*k) := by
  classical
  calc
    _ ≤ _ := card_image_le
    _ = n.choose k*n.choose k := by simp [card_product]
    _ ≤ n^k*n^k := Nat.mul_le_mul (Nat.choose_le_pow n k) (Nat.choose_le_pow n k)
    _ = n^(2*k) := by rw [two_mul,pow_add]
    _ ≤ _ := Nat.pow_le_pow_left (by omega) _

private noncomputable def lengthAt (s t : ℕ) (L : ℝ) :=
  ⌈(32*(s:ℝ)/t)^2*L⌉₊

/-- One finite forbidden set simultaneously controls all self-sum roots of
the given size. The parameters keep rounding out of the mass argument. -/
theorem controls (s k m : ℕ) (hsn : s ≤ n) (q L : ℝ)
    (hq : 0 < q) (hm : q*n ≤ m) (hL : 1 ≤ L) (hlog : log (4*(n:ℝ)) ≤ L) :
    ∃ F : Finset (ZMod n), F.card ≤ 2*m ∧
      (∀ X Y : Finset (ZMod n), X.card=k → Y.card=k → Disjoint F (X+Y) →
        q*(X+Y).card ≤ (2*(k:ℝ)+2)*L) ∧
      ∀ A : Finset (ZMod n), A.card=s → Disjoint F (A+A) →
        ∀ t : ℕ, 0<t → t≤s →
        (q:ℝ)*((univ.filter (fun g => t ≤ (AlonRectangles.reps A g).card)).card:ℝ) ≤
          1027*((s:ℝ)/t)^2*L^2 := by
  classical
  have hn := NeZero.pos n
  have hb : 1 < 4*n := by omega
  have hm' : q*Fintype.card (ZMod n) ≤ m := by simpa using hm
  let len := fun t => lengthAt s t L
  obtain ⟨F₁,hF₁,tests₁⟩ := AlonHitting.hit_families (G := ZMod n) (range (s+1))
    (fun t => AlonFourier.family n s t (len t)) len hb
    (by rw [card_range]; nlinarith) (fun t _ => AlonFourier.family_card ..) q hm'
  obtain ⟨F₂,hF₂,tests₂⟩ := AlonHitting.hit_families (G := ZMod n) ({()} : Finset Unit)
    (fun _ => rect n k) (fun _ => 2*k) hb (by simp; nlinarith)
    (fun _ _ => rect_card k) q hm'
  refine ⟨F₁ ∪ F₂,(card_union_le ..).trans (by omega),?_,?_⟩
  · intro X Y hx hy hd
    have hX : X ∈ (univ : Finset (ZMod n)).powersetCard k := mem_powersetCard.mpr ⟨subset_univ _,hx⟩
    have hY : Y ∈ (univ : Finset (ZMod n)).powersetCard k := mem_powersetCard.mpr ⟨subset_univ _,hy⟩
    have hD : X+Y ∈ rect n k := mem_image.mpr ⟨(X,Y),mem_product.mpr ⟨hX,hY⟩,rfl⟩
    have H := tests₂ () (mem_singleton_self _) (X+Y) hD (hd.mono_left (subset_union_right))
    push_cast at H
    exact H.trans (mul_le_mul_of_nonneg_left hlog (by positivity))
  · intro A hA hd t ht hts
    have ht' : (0:ℝ)<t := by exact_mod_cast ht
    have hts' : (t:ℝ) ≤ s := by exact_mod_cast hts
    have hs' : (0:ℝ) < s := ht'.trans_le hts'
    have hratio : 1 ≤ (s:ℝ)/t := (one_le_div ht').mpr hts'
    have hpos : 0 < (32*(s:ℝ)/t)^2*L := by positivity
    have hlen : 0 < len t := Nat.ceil_pos.mpr hpos
    have hmin : (32*(s:ℝ)/t)^2*L ≤ (len t:ℝ) := Nat.le_ceil _
    have hmax : (len t:ℝ) ≤ (32*(s:ℝ)/t)^2*L+1 := (Nat.ceil_lt_add_one hpos.le).le
    have hlog2 : log (2*(n:ℝ)) ≤ L := (Real.log_le_log (by positivity) (by linarith)).trans hlog
    have hsize : log (2*(n:ℝ)) ≤ (len t:ℝ)*((t:ℝ)/(32*A.card))^2 := by
      rw [hA]
      have H := mul_le_mul_of_nonneg_right hmin (sq_nonneg ((t:ℝ)/(32*s)))
      calc
        _ ≤ _ := hlog2
        _ = ((32*(s:ℝ)/t)^2*L)*((t:ℝ)/(32*s))^2 := by field_simp
        _ ≤ _ := H
    obtain ⟨D,hD,hsub,hcover⟩ := AlonFourier.cover_level A ht (hA ▸ hts) hlen hsize
    rw [hA] at hD
    have HH := tests₁ t (mem_range.mpr (by omega)) D hD
      ((hd.mono_left subset_union_left).mono_right hsub)
    have incl : (univ.filter (fun g => t ≤ (AlonRectangles.reps A g).card)) ⊆ D :=
      fun g hg => hcover g (mem_filter.mp hg).2
    have hr2 : 1 ≤ ((s:ℝ)/t)^2 := by nlinarith
    calc
      _ ≤ q*(D.card:ℝ) := mul_le_mul_of_nonneg_left (by exact_mod_cast card_le_card incl) hq.le
      _ ≤ _ := HH
      _ ≤ ((len t:ℝ)+2)*L := mul_le_mul_of_nonneg_left (by simpa using hlog) (by positivity)
      _ ≤ ((32*(s:ℝ)/t)^2*L+3)*L := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      _ ≤ _ := by
        have H : 1 ≤ ((s:ℝ)/t)^2*L := one_le_mul_of_one_le_of_one_le hr2 hL
        have := mul_le_mul_of_nonneg_right H (by linarith : 0 ≤ L)
        rw [show 32*(s:ℝ)/t = 32*((s:ℝ)/t) by ring]
        nlinarith

#print axioms controls
private theorem total_reps (A : Finset (ZMod n)) :
    (∑ g, ((AlonRectangles.reps A g).card:ℝ)) = (A.card:ℝ)^2 := by
  classical
  calc
    _ = ∑ g : ZMod n, ∑ a ∈ A, if g-a ∈ A then (1:ℝ) else 0 := by
      apply sum_congr rfl
      intro g _
      simp [AlonRectangles.reps]
    _ = ∑ a ∈ A, ∑ g : ZMod n, if g-a ∈ A then (1:ℝ) else 0 := sum_comm
    _ = ∑ _a ∈ A, (A.card:ℝ) := by
      apply sum_congr rfl
      intro a _
      have eqn := Equiv.sum_comp (Equiv.addRight (-a)) (fun z => if z ∈ A then (1:ℝ) else 0)
      calc
        _ = ∑ g : ZMod n, if g ∈ A then (1:ℝ) else 0 := by
          rw [←eqn]
          apply sum_congr rfl
          intro g _
          by_cases hh : g + -a ∈ A <;> simp [sub_eq_add_neg,hh]
        _ = _ := by simp
    _ = _ := by simp [sq]

def blockSize (U L : ℕ) := 32*U^2*L
def height (U L : ℕ) := 64*U*L
def limit (U L : ℕ) := blockSize U L * height U L

/-- A first forbidden set of at most two lists of length ceil(n/U²) forces every
root that avoids it to have fewer than 2048 U³ L² elements. -/
theorem root_bound (U L : ℕ) (hU : 0 < U) (hL : 0 < L) (hlog : log (4*(n:ℝ)) ≤ L)
    (fit : limit U L ≤ n) :
    ∃ F : Finset (ZMod n), F.card ≤ 2*⌈(n:ℝ)/(U:ℝ)^2⌉₊ ∧
      ∀ A : Finset (ZMod n), Disjoint F (A+A) → A.card < limit U L := by
  classical
  let k := blockSize U L
  let h := height U L
  let s := limit U L
  let m := ⌈(n:ℝ)/(U:ℝ)^2⌉₊
  let q := 1/(U:ℝ)^2
  have hq : 0 < q := by dsimp [q]; positivity
  have hk : 2 ≤ k := by
    have := Nat.mul_pos (Nat.pow_pos hU (n := 2)) hL
    dsimp [k,blockSize]; nlinarith
  have hh : 0 < h := by dsimp [h,height]; positivity
  have hks : k ≤ s := by
    change k ≤ k*h
    exact Nat.le_mul_of_pos_right _ hh
  have hL' : (1:ℝ) ≤ L := by exact_mod_cast (show 1 ≤ L by omega)
  have hm : q*n ≤ m := by
    calc
      _ = (n:ℝ)/(U:ℝ)^2 := by dsimp [q]; ring
      _ ≤ _ := Nat.le_ceil _
  obtain ⟨F,hF,hrect,hhigh⟩ := controls (n := n) s k m fit q L hq hm hL' hlog
  refine ⟨F,hF,fun A hd => ?_⟩
  by_contra! hbig
  obtain ⟨A₀,hsub,hc⟩ := exists_subset_card_eq hbig
  have hD : Disjoint F (A₀+A₀) := hd.mono_right (by
    intro g hg
    obtain ⟨a,ha,b,hb,he⟩ := mem_add.mp hg
    exact mem_add.mpr ⟨_,hsub ha,_,hsub hb,he⟩)
  let B : ℝ := (2*(k:ℝ)+2)*L*(U:ℝ)^2
  let H : ℝ := 1027*(s:ℝ)^2*(L:ℝ)^2*(U:ℝ)^2
  let R := h^2
  have hR : 0 < R := pow_pos hh _
  have hkr : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hhr : (0:ℝ) < h := by exact_mod_cast hh
  have hRval : ((A₀.card:ℝ)/k)^2 = (R:ℝ) := by
    change A₀.card = s at hc
    rw [hc]; change (((k*h:ℕ):ℝ)/k)^2 = ((h^2:ℕ):ℝ)
    push_cast; field_simp
  have thin := AlonRectangles.rectangle_mass A₀ hk (hc ▸ hks) B (by
    intro X hx Y hy
    obtain ⟨hx',hxk⟩ := mem_powersetCard.mp hx
    obtain ⟨hy',hyk⟩ := mem_powersetCard.mp hy
    have hxy : X+Y ⊆ A₀+A₀ := by
      intro a ha
      obtain ⟨x,hx,y,hy,he⟩ := mem_add.mp ha
      exact mem_add.mpr ⟨_,hx' hx,_,hy' hy,he⟩
    have H' := hrect X Y hxk hyk (hD.mono_right hxy)
    dsimp only [q] at H'; dsimp only [B]
    rw [one_div,←div_eq_inv_mul] at H'
    exact (div_le_iff₀ (by positivity)).mp H')
  rw [hRval] at thin
  let r (g : ZMod n) := (AlonRectangles.reps A₀ g).card
  have cap (g : ZMod n) : r g ≤ s := by
    exact (card_filter_le ..).trans_eq hc
  have pop (j : ℕ) (_ : R ≤ j) :
      (∑ g : ZMod n, if j+1 ≤ r g then (1:ℝ) else 0) ≤ H/((j+1:ℕ):ℝ)^2 := by
    by_cases hs : j+1 ≤ s
    · have high := hhigh A₀ hc hD (j+1) (by omega) hs
      rw [←sum_filter]; simp only [sum_const,nsmul_eq_mul,mul_one]
      dsimp only [q] at high
      rw [one_div,←div_eq_inv_mul] at high
      have hi := (div_le_iff₀ (by positivity)).mp high
      dsimp only [H,r]
      rwa [div_pow,←mul_div_assoc,div_mul_eq_mul_div,div_mul_eq_mul_div] at hi
    · have zero (g : ZMod n) : ¬ j+1 ≤ r g := by have := cap g; omega
      simp only [if_neg (zero _),sum_const_zero]
      dsimp only [H]; positivity
  have hmass := AlonTails.mass_bound univ r R s hR H B (by dsimp [H]; positivity)
    (fun x _ => (cap x).trans (by omega)) pop thin
  change (∑ g, ((AlonRectangles.reps A₀ g).card:ℝ)) ≤ _ at hmass
  rw [total_reps,hc] at hmass
  have hB : B ≤ 3*(k:ℝ)*L*(U:ℝ)^2 := by
    have hk2 : (2:ℝ) ≤ k := by exact_mod_cast hk
    dsimp only [B]
    gcongr
    linarith
  have hscale : (2*(R:ℝ))*B ≤ (3/16:ℝ)*(s:ℝ)^2 := by
    calc
      _ ≤ _ := mul_le_mul_of_nonneg_left hB (by positivity)
      _ = _ := by dsimp [R,s,k,h,limit,blockSize,height]; push_cast; ring
  have hhighscale : H/(R:ℝ) ≤ (1/2:ℝ)*(s:ℝ)^2 := by
    apply (div_le_iff₀ (by exact_mod_cast hR)).mpr
    dsimp [R,H,s,h,limit,blockSize,height]; push_cast
    ring_nf
    gcongr
    norm_num
  have hsp : (0:ℝ)<(s:ℝ)^2 := by
    have hs : 0 < s := by omega
    positivity
  linarith

#print axioms root_bound
private theorem sum_small (n s : ℕ) (hn : 0 < n) :
    (∑ i ∈ range s, n.choose i) ≤ (n+1)^s := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [sum_range_succ,pow_succ]
    have h := (Nat.choose_le_pow n s).trans (Nat.pow_le_pow_left (Nat.le_succ n) s)
    have hn' := Nat.le_mul_of_pos_right ((n+1)^s) hn
    nlinarith

private theorem choose_lower (m w b : ℕ) (fit : (w+1)*b ≤ m) :
    w^b ≤ m.choose b := by
  apply Nat.le_of_mul_le_mul_left (c := b.factorial) _ b.factorial_pos
  calc
    _ ≤ _ := Nat.mul_le_mul_right (w^b) (Nat.factorial_le_pow b)
    _ = (b*w)^b := (Nat.mul_pow ..).symm
    _ ≤ (m+1-b)^b := Nat.pow_le_pow_left (by rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm w b] at fit; omega) b
    _ ≤ _ := Nat.pow_sub_le_descFactorial m b
    _ = _ := Nat.descFactorial_eq_factorial_mul_choose .. 

/-- Unconditional finite bound on the number of missing elements. -/
theorem finite_obstruction (U L : ℕ) (hU : 0 < U) (hL : 0 < L) (hlog : log (4*(n:ℝ)) ≤ L)
    (entropy : n+1 < U^6)
    (space : 2*⌈(n:ℝ)/(U:ℝ)^2⌉₊ + (U+1)*(6*limit U L) ≤ n) :
    ∃ T : Finset (ZMod n), T.card ≤ 2*⌈(n:ℝ)/(U:ℝ)^2⌉₊ + 6*limit U L ∧
      ∀ A : Finset (ZMod n), A+A ≠ Tᶜ := by
  let s := limit U L
  have hs : 0 < s := by dsimp [s,limit,blockSize,height]; positivity
  change _ + (U+1)*(6*s) ≤ n at space
  have fit : s ≤ n := by
    have H : 6*s ≤ (U+1)*(6*s) := Nat.le_mul_of_pos_left _ (by omega)
    exact (show s ≤ 6*s by omega).trans (H.trans (by omega))
  obtain ⟨F,hF,hroot⟩ := root_bound (n := n) U L hU hL hlog fit
  have hfit : (U+1)*(6*s) ≤ n-F.card := by omega
  have more : (∑ i ∈ range s, n.choose i) < (n-F.card).choose (6*s) := by
    calc
      _ ≤ _ := sum_small n s (NeZero.pos n)
      _ < (U^6)^s := Nat.pow_lt_pow_left entropy (by omega)
      _ = U^(6*s) := (pow_mul ..).symm
      _ ≤ _ := choose_lower _ _ _ hfit
  obtain ⟨T,hT,nt⟩ := AlonCounting.count_to_obstruction F s (6*s) hroot (by simpa using more)
  exact ⟨T,hT.trans (Nat.add_le_add_right hF _),nt⟩

#print axioms finite_obstruction
end AlonGlobalBound

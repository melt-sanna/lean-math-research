import DifferencePatterns
import WideWindow
open Finset
namespace EgyptianWindow

/-- Fixed relative interval, fixed slopes. This is the explicitly identified
external analytic input to the asymptotic result. -/
def ShortPrimes : Prop :=
  ∃ k : ℕ, ∀ F : Finset ℕ, F.card = k → (∀ a ∈ F, 0 < a) →
    ∃ N : ℕ, ∀ X ≥ N, ∃ t, X ≤ t ∧ 8*t ≤ 9*X ∧
      ∃ a ∈ F, ∃ b ∈ F, a < b ∧ (a*t+1).Prime ∧ (b*t+1).Prime

/-- Fixed slopes, constant intercept one and the full dyadic sieve interval. -/
def FixedDyadic : Prop :=
  ∃ k : ℕ, ∀ F : Finset ℕ, F.card = k → (∀ a ∈ F, 0 < a) →
    ∃ N : ℕ, ∀ X ≥ N, ∃ t, X ≤ t ∧ t ≤ 2*X ∧
      ∃ a ∈ F, ∃ b ∈ F, a < b ∧ (a*t+1).Prime ∧ (b*t+1).Prime

theorem fixed_of_short (input : ShortPrimes) : FixedDyadic := by
  obtain ⟨k,law⟩ := input
  refine ⟨k,fun F sz pos => ?_⟩
  obtain ⟨N,h⟩ := law F sz pos
  refine ⟨N,fun X hx => ?_⟩
  obtain ⟨t,l,u,p⟩ := h X hx
  exact ⟨t,l,by omega,p⟩

theorem dense_large {P : ℕ → Prop} (h : Dense P) (J : ℕ) : ∃ j ≥ J, P j := by
  classical
  by_contra! no
  obtain ⟨d,_,hd⟩ := h
  obtain ⟨N,lo,L,count⟩ := hd (d*J+1)
  have sub : initialSet (fun n => P (L+n)) N ⊆ range J := by
    intro i hi
    by_contra hn
    have bigger : J ≤ i := by simpa using hn
    exact no (L+i) (by omega) (in_initial.mp hi).2
  have cap : (initialSet (fun n => P (L+n)) N).card ≤ J := by simpa using card_le_card sub
  have := count.trans (Nat.mul_le_mul_left d cap)
  omega

private theorem position {m R Q d V t x U w : ℕ} (hm : 16 ≤ m) (qpos : 0 < Q)
    (dpos : 0 < d) (low : Q ≤ d) (high : 16*d ≤ 17*Q)
    (room : 1024*(U+1) ≤ R) (hx : x ≤ U) (hd : d ≤ U)
    (anchorLow : 126*(m*R*Q) ≤ 256*(V*t)) (anchorHigh : 128*(V*t) ≤ 127*(m*R*Q))
    (location : d*w = V*t+x) : w+2 ≤ m*R ∧ 10*((m+1)*R) ≤ 23*w := by
  have mR : R ≤ m*R := by simpa using Nat.mul_le_mul_right R (show 1 ≤ m by omega)
  have mult : m*R ≤ m*R*Q := by simpa using Nat.mul_le_mul_left (m*R) qpos
  have axis := Nat.mul_le_mul_left (m*R) low
  constructor
  · apply Nat.le_of_mul_le_mul_right (c := d) _ dpos
    nlinarith only [room,hx,hd,anchorHigh,location,mR,mult,axis]
  · apply Nat.le_of_mul_le_mul_right (c := d) _ dpos
    have cap := Nat.mul_le_mul_left ((m+1)*R) high
    have ratio := Nat.mul_le_mul_right (R*Q) hm
    nlinarith only [cap,ratio,anchorLow,location,Nat.zero_le x]

/-- One phase of a dyadic block. -/
def badPhase (m j : ℕ) := ∃ M, m*2^j ≤ M ∧ M ≤ (m+1)*2^j ∧ ¬Good M

theorem sparse_phase_fixed (analytic : FixedDyadic) (m : ℕ) (hm : 16 ≤ m) : Sparse (badPhase m) := by
  classical
  apply sparse_iff.mpr
  intro dense
  obtain ⟨k,primes⟩ := analytic
  obtain ⟨F,s,P,sz,den,_,pos,pattern⟩ := difference_pattern (badPhase m) dense k
  let U := F.sup id
  let V := U.factorial
  let g (x : ℕ) := V/x
  have vpos : 0 < V := Nat.factorial_pos _
  have ux (x : ℕ) (hx : x ∈ F) : x ≤ U := le_sup (f := id) hx
  have fac (x : ℕ) (hx : x ∈ F) : x ∣ V := Nat.dvd_factorial (pos x hx) (ux x hx)
  have gp (x : ℕ) (hx : x ∈ F) : 0 < g x := Nat.div_pos (Nat.le_of_dvd vpos (fac x hx)) (pos x hx)
  have ident (x : ℕ) (hx : x ∈ F) : g x*x=V := Nat.div_mul_cancel (fac x hx)
  have card : (F.image g).card = k := by
    rw [card_image_of_injOn,sz]
    intro x hx y hy he
    apply Nat.eq_of_mul_eq_mul_left (gp x hx)
    rw [ident x hx,he,ident y hy]
  obtain ⟨N,law⟩ := primes (F.image g) card (by
    rintro b hb; obtain ⟨x,hx,rfl⟩ := mem_image.mp hb; exact gp x hx)
  let K := 3*U
  let J := 1024*(U+1)+256*V+256*V*(N+K*K.factorial+1)
  obtain ⟨j,hh,hP⟩ := dense_large den J
  let A := m*2^(j+s)
  have geo : J ≤ 2^j := hh.trans (Nat.lt_two_pow_self.le)
  have jA : 2^j ≤ A := by
    have hpow : (2:ℕ)^j ≤ 2^(j+s) := Nat.pow_le_pow_right (by decide) (by omega)
    exact hpow.trans (by simpa [A] using Nat.mul_le_mul_right (2^(j+s)) (show 1 ≤ m by omega))
  let X := 127*A/(256*V)
  have xp : 256*V > 0 := by positivity
  have xlo : N+K*K.factorial+1 ≤ X := by
    apply (Nat.le_div_iff_mul_le xp).mpr
    have := geo.trans jA
    dsimp [J] at this
    rw [Nat.mul_comm]; omega
  obtain ⟨t,ht,ht',_,ha,_,hb,hlt,pa,pb⟩ := law X (by omega)
  obtain ⟨y,hy,rfl⟩ := mem_image.mp ha
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hb
  have xy : x < y := by
    by_contra! h
    exact (not_le_of_gt hlt) (Nat.div_le_div_left h (pos y hy))
  obtain ⟨dv,f,hf,lo,hi,bad⟩ := pattern x hx y hy xy
  let d := y-x
  obtain ⟨l,hl⟩ := dv
  change x=d*l at hl
  have dp : 0 < d := by dsimp [d]; omega
  have ey : y=d*(l+1) := by rw [Nat.mul_add,Nat.mul_one,←hl]; dsimp [d]; omega
  let w := l*(g x*t+1)
  have loc : d*w=V*t+x := by dsimp [w]; calc
    _ = (g x*(d*l))*t+d*l := by ring
    _ = _ := by rw [←hl,ident x hx]
  have next : w+1=(l+1)*(g y*t+1) := by
    apply Nat.eq_of_mul_eq_mul_left dp
    calc
      d*(w+1) = V*t+y := by rw [Nat.mul_add,loc,Nat.mul_one]; dsimp [d]; omega
      _ = (g y*(d*(l+1)))*t+d*(l+1) := by rw [←ey,ident y hy]
      _ = _ := by ring
  let R := 2^(j+f)
  let Q := 2^(s-f)
  have splitA : m*R*Q=A := by
    dsimp [A,R,Q]; rw [Nat.mul_assoc,←pow_add,show j+f+(s-f)=j+s by omega]
  have xu : 256*V*X ≤ 127*A := by simpa [X,Nat.mul_comm] using Nat.div_mul_le_self (127*A) (256*V)
  have xl : 127*A < 256*V*(X+1) := (Nat.div_lt_iff_lt_mul xp).mp (show X<X+1 by omega) |>.trans_eq (Nat.mul_comm ..)
  have Hroom : 256*V ≤ A := by have := geo.trans jA; dsimp [J] at this; omega
  have aLo : 126*(m*R*Q) ≤ 256*(V*t) := by
    rw [splitA]
    nlinarith only [Hroom,xl,Nat.mul_le_mul_left V ht]
  have aHi : 128*(V*t) ≤ 127*(m*R*Q) := by
    rw [splitA]
    nlinarith only [xu,Nat.mul_le_mul_left V ht',Nat.zero_le A]
  have room : 1024*(U+1) ≤ R := by
    have h : (2:ℕ)^j ≤ 2^(j+f) := Nat.pow_le_pow_right (by decide) (show j ≤ j+f by omega)
    dsimp [J] at geo
    exact (by omega : 1024*(U+1) ≤ 2^j).trans h
  obtain ⟨wl,wu⟩ := position hm (Nat.two_pow_pos _) dp lo hi room (ux x hx)
    ((Nat.sub_le y x).trans (ux y hy)) aLo aHi loc
  obtain ⟨M,hm₁,hm₂,notGood⟩ := bad j hP
  have lU : l+1 ≤ U := by
    have h := Nat.mul_le_mul_right (l+1) dp
    rw [Nat.one_mul,←ey] at h
    exact h.trans (ux y hy)
  have pbound (z : ℕ) (hz : z ∈ F) : K*K.factorial < g z*t+1 := by
    have h : t ≤ g z*t := by simpa using Nat.mul_le_mul_right t (gp z hz)
    omega
  apply notGood
  apply good_wide_interval pb pa (K := K) (by dsimp [K]; omega)
    (pbound x hx) (pbound y hy) ?_ ⟨l,Nat.mul_comm ..⟩ ⟨l+1,next.trans (Nat.mul_comm ..)⟩
    (wl.trans hm₁) ((Nat.mul_le_mul_left 10 hm₂).trans wu) (by
      have rbig : R ≤ (m+1)*R := by simpa using Nat.mul_le_mul_right R (show 1≤m+1 by omega)
      omega)
  constructor
  · dsimp [K,w]; rw [←Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (by omega)
  · have h := next.trans_le (Nat.mul_le_mul_right (g y*t+1) lU)
    change 3*w ≤ 3*U*(g y*t+1)
    nlinarith only [h]

theorem sparse_phase (analytic : ShortPrimes) (m : ℕ) (hm : 16 ≤ m) : Sparse (badPhase m) :=
  sparse_phase_fixed (fixed_of_short analytic) m hm

#print axioms sparse_phase_fixed

/-- A dyadic interval containing even one offending maximum denominator. -/
def badBlock (j : ℕ) : Prop := ∃ M, 2^j ≤ M ∧ M < 2^(j+1) ∧ ¬Good M

theorem sparse_dyadic_blocks_fixed (analytic : FixedDyadic) : Sparse badBlock := by
  classical
  have h := sparse_exists (F := Icc 16 31) (P := badPhase)
    (fun m hm => sparse_phase_fixed analytic m (mem_Icc.mp hm).1)
  intro d
  obtain ⟨X,hX⟩ := h (2*d)
  refine ⟨X+8*d+1,fun N hn L => ?_⟩
  let Q (j : ℕ) := ∃ m ∈ Icc 16 31, badPhase m j
  have cover : initialSet (fun n => badBlock (L+n)) N ⊆ range 4 ∪ (initialSet (fun n => Q (L+n)) N).image (·+4) := by
    intro i hi
    obtain ⟨hin,M,lo,up,bad⟩ := in_initial.mp hi
    by_cases lt : i < 4
    · exact mem_union_left _ (mem_range.mpr lt)
    · let j := i-4
      have eqn : i=j+4 := by dsimp [j]; omega
      have hpow : 2^(L+i)=(2:ℕ)^(L+j)*16 := by rw [eqn,←Nat.add_assoc,pow_add]; norm_num
      rw [pow_succ,hpow] at up
      rw [hpow] at lo
      let m := M/2^(L+j)
      have pp := Nat.two_pow_pos (L+j)
      have ml : 16 ≤ m := (Nat.le_div_iff_mul_le pp).mpr (by linarith)
      have mu : m < 32 := (Nat.div_lt_iff_lt_mul pp).mpr (by linarith)
      have uq : M < (m+1)*2^(L+j) := (Nat.div_lt_iff_lt_mul pp).mp (Nat.lt_succ_self m)
      have occupied : Q (L+j) := ⟨m,mem_Icc.mpr ⟨ml,by omega⟩,M,Nat.div_mul_le_self ..,uq.le,bad⟩
      exact mem_union_right _ (mem_image.mpr ⟨j,in_initial.mpr ⟨by omega,occupied⟩,eqn.symm⟩)
  have count := (card_le_card cover).trans (card_union_le _ _)
  have bound : (initialSet (fun n => badBlock (L+n)) N).card ≤ 4+(initialSet (fun n => Q (L+n)) N).card := by
    simpa using count.trans (Nat.add_le_add_left card_image_le _)
  have rare : (2*d)*(initialSet (fun n => Q (L+n)) N).card < N := hX N (by omega) L
  have scaled := Nat.mul_le_mul_left d bound
  rw [Nat.mul_assoc] at rare
  rw [Nat.mul_add] at scaled
  omega

theorem sparse_dyadic_blocks (analytic : ShortPrimes) : Sparse badBlock :=
  sparse_dyadic_blocks_fixed (fixed_of_short analytic)

#print axioms sparse_dyadic_blocks_fixed
end EgyptianWindow

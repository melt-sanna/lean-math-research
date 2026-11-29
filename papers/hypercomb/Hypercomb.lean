import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The zeros of the uniform linear hypercomb polynomial. -/
namespace Hypercomb
open Polynomial Complex
open scoped ComplexConjugate
noncomputable section

/-- Spine-private multiplicity a, tooth-private multiplicity b.
The uniform hypercomb has a = ℓ-2 and b = ℓ-1. -/
def value {R : Type*} [CommRing R] (a b x : R) : ℕ → R
  | 0 => 1 + (b+1)*x
  | 1 => (1+b*x)^2*(1+a*x)+2*x*(1+b*x)
  | n+2 => (1+b*x)*((1+a*x)*value a b x (n+1)+x*value a b x n)

def poly (a b : ℝ) (n : ℕ) : ℝ[X] := value (C a) (C b) X n

theorem map_value {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (a b x : R) (n : ℕ) : f (value a b x n) = value (f a) (f b) (f x) n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [value]
  | one => simp [value, show f 2 = 2 from map_ofNat f 2]
  | more n h₀ h₁ => simp [value, h₀, h₁]

def size (p : ℂ) : ℝ := p.re^2+p.im^2
private theorem size_nn (p : ℂ) : 0 ≤ size p := by unfold size; positivity
private theorem mul_bar (p : ℂ) : p*conj p = (size p:ℂ) := by
  rw [Complex.mul_conj]; exact congrArg Complex.ofReal (by simp [size, normSq_apply, pow_two])

/-- Consecutive continuants, with the left endpoint correction h. -/
def pair (w h : ℂ) : ℕ → ℂ × ℂ
  | 0 => (1,w+h)
  | n+1 => let (p,q) := pair w h n; (q,w*q+p)

private theorem energy (w h : ℂ) (n : ℕ) :
    let (p,q) := pair w h n
    ∃ S T : ℝ, 1 ≤ S ∧ |T| ≤ 2*S-1-size p ∧
      q*conj p = w*(S:ℂ)+h+I*(T:ℂ) := by
  induction n with
  | zero =>
    refine ⟨1,0,le_rfl,?_,?_⟩ <;> norm_num [pair,size]
  | succ n ih =>
    obtain ⟨p,q,hp⟩ : ∃ p q, pair w h n = (p,q) := ⟨_,_,rfl⟩
    rw [hp] at ih
    obtain ⟨S,T,hS,hT,eq⟩ := ih
    simp only [pair,hp]
    let e := (p*conj q).im
    have eb : |2*e| ≤ size p+size q := by
      dsimp [e,size]
      rw [abs_le]
      constructor <;> nlinarith [sq_nonneg (p.re-q.im),sq_nonneg (p.im+q.re),
        sq_nonneg (p.re+q.im),sq_nonneg (p.im-q.re)]
    have swap : p*conj q = q*conj p + I*((2*e:ℝ):ℂ) := by
      dsimp [e]; apply Complex.ext <;> simp [mul_re,mul_im] <;> ring
    refine ⟨S+size q,T+2*e,by linarith [size_nn q],?_,?_⟩
    · exact (abs_add_le ..).trans (by linarith [eb,hT])
    · rw [add_mul, mul_assoc, mul_bar, swap, eq]
      push_cast; ring

private def fence (w h : ℂ) : ℕ → ℂ
  | 0 => 1+h^2
  | n+1 => (pair w h n).2+h*(pair w h n).1

private theorem fence_rec (w h : ℂ) (n : ℕ) :
    fence w h (n+2) = w*fence w h (n+1)+fence w h n := by
  cases n with
  | zero => simp [fence,pair]; ring
  | succ n =>
    obtain ⟨p,q,hp⟩ : ∃ p q, pair w h n = (p,q) := ⟨_,_,rfl⟩
    simp only [fence,pair,hp]; ring

private theorem scaled (a b z s : ℂ) (hz : z ≠ 0) (hs : s ≠ 0)
    (eq : s^2 = b+z⁻¹) (n : ℕ) :
    value a b z n = (1+b*z)*(z*s)^n*fence ((1+a*z)*s) s⁻¹ n := by
  have v : 1+b*z=z*s^2 := by rw [eq]; field_simp; ring
  induction n using Nat.twoStepInduction with
  | zero => simp only [value, pow_zero, mul_one, fence]; calc
      1+(b+1)*z = (1+b*z)+z := by ring
      _ = _ := by rw [v]; field_simp; ring
  | one => simp only [value, pow_one, fence, pair]; rw [v]; field_simp; ring
  | more n h₀ h₁ =>
    simp only [value, fence_rec, h₀, h₁]
    rw [v]; simp only [pow_succ]; ring

private theorem quotient (w h : ℂ) (n : ℕ) (eq : fence w h (n+1)=0) :
    ∃ r t : ℝ, 0 ≤ r ∧ |t| ≤ 2 ∧ w+h*(r:ℂ)+I*(t:ℂ)=0 := by
  obtain ⟨p,q,hp⟩ : ∃ p q, pair w h n = (p,q) := ⟨_,_,rfl⟩
  have e := energy w h n
  rw [hp] at e
  obtain ⟨S,T,hS,hT,he⟩ := e
  change (pair w h n).2 + h*(pair w h n).1 = 0 at eq
  rw [hp] at eq
  have full : w*(S:ℂ)+h*((1+size p:ℝ):ℂ)+I*(T:ℂ) = 0 := by
    have z := congrArg (fun x : ℂ => x*conj p) eq
    dsimp at z
    rw [add_mul, mul_assoc, mul_bar, he] at z
    push_cast
    linear_combination z
  have pos : 0<S := by linarith
  refine ⟨(1+size p)/S,T/S,div_nonneg (by linarith [size_nn p]) pos.le,?_,?_⟩
  · rw [abs_div, abs_of_pos pos, div_le_iff₀ pos]; linarith [size_nn p]
  · push_cast
    field_simp [ne_of_gt pos] at *
    linear_combination full

/-- Scalar sector estimate after the continuant energy identity. -/
private theorem geometry (h k a b r t J N : ℝ)
    (hJ : J=h^2+k^2) (jpos : 0<J) (npos : 0<N)
    (ha : 0<a) (hb : 2≤b) (hr : 0≤r) (ht : |t|≤2)
    (e₁ : (J+r)*N = a*J*(b-J))
    (e₂ : k*((J-r)*N-a*J*(J+b))+t*N*J=0) :
    h^2-k^2-b < 0 ∧ (2*h*k)^2 < 3*(h^2-k^2-b)^2 := by
  let d := b-J
  have hd : 0<d := by
    change 0<b-J
    have pos : 0<(J+r)*N := mul_pos (by linarith) npos
    rw [e₁] at pos
    exact pos_of_mul_pos_right pos (by positivity)
  have et : t*J*d = 2*k*(J^2+b*r) := by
    apply (mul_left_cancel₀ npos.ne' : N*_ = N*_ → _)
    dsimp [d]; linear_combination (b-J)*e₂ - k*(J+b)*(sub_eq_zero.mpr e₁)
  have key : |k| *J ≤ d := by
    have lhs := congrArg abs et
    rw [abs_mul, abs_mul, abs_of_pos hd, abs_of_pos jpos, abs_mul, abs_mul,
      abs_of_nonneg (by positivity : 0≤(2:ℝ)), abs_of_nonneg (by positivity : 0≤J^2+b*r)] at lhs
    have tt := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ht jpos.le) hd.le
    have hkr : 0≤|k| *(b*r) := by positivity
    have lim : (|k| *J)*J ≤ d*J := by nlinarith only [tt,lhs,hkr]
    exact le_of_mul_le_mul_right lim jpos
  have re : h^2-k^2-b= -(d+2*k^2) := by dsimp [d]; rw [hJ]; ring
  refine ⟨by rw [re]; nlinarith [sq_nonneg k],?_⟩
  by_cases large : 4≤3*J
  · have lim := mul_self_le_mul_self (mul_nonneg (abs_nonneg k) jpos.le) key
    rw [mul_mul_mul_comm, abs_mul_abs_self] at lim
    have h₁ : 4*(k^2*J) ≤ 3*d^2 := by
      nlinarith only [lim, mul_nonneg (show 0≤3*J-4 by linarith) (mul_nonneg (sq_nonneg k) jpos.le)]
    have hh : h^2≤J := by rw [hJ]; nlinarith [sq_nonneg k]
    by_cases kz : k=0
    · rw [re,kz]; simp; positivity
    rw [re]; nlinarith only [mul_pos hd (sq_pos_of_ne_zero kz), h₁, mul_nonneg (sub_nonneg.mpr hh) (sq_nonneg k),
      mul_nonneg hd.le (sq_nonneg k), sq_nonneg (k^2)]
  · have small : J ≤ 2*b/3 := by linarith
    have lim := mul_self_le_mul_self jpos.le small
    have id : (h^2-k^2)^2 + (2*h*k)^2 = J^2 := by rw [hJ]; ring
    nlinarith only [lim, id, sq_nonneg (4*(h^2-k^2)-3*b), sq_pos_of_pos (show 0<b by linarith)]

def Sector (z : ℂ) : Prop := z.re < 0 ∧ z.im^2 < 3*z.re^2

private theorem scalar (a b r t : ℝ) (s : ℂ)
    (ha : 0<a) (hb : 2≤b) (hr : 0≤r) (ht : |t|≤2)
    (eq : (1+(a:ℂ)*(s^2-b)⁻¹)*s+s⁻¹*(r:ℂ)+I*(t:ℂ)=0)
    (hw : (s^2-(b:ℂ)).im ≠ 0) : Sector ((s^2-(b:ℂ))⁻¹) := by
  let w := s^2-(b:ℂ)
  have wr : w.re=s.re^2-s.im^2-b := by dsimp [w]; simp [pow_two,mul_re]
  have wi : w.im=2*s.re*s.im := by dsimp [w]; simp [pow_two,mul_im]; ring
  have sh : s.re ≠ 0 := by intro e; apply hw; change w.im=0; rw [wi,e]; ring
  have sn : s ≠ 0 := by intro e; exact sh (by simp [e])
  have wn : w ≠ 0 := by intro e; apply hw; change w.im=0; rw [e]; rfl
  let J := normSq s
  let N := normSq w
  have jp : 0<J := normSq_pos.mpr sn
  have np : 0<N := normSq_pos.mpr wn
  have jform : J=s.re^2+s.im^2 := by simp [J,normSq_apply,pow_two]
  change (1+(a:ℂ)*w⁻¹)*s+s⁻¹*(r:ℂ)+I*(t:ℂ)=0 at eq
  have er := congrArg Complex.re eq
  have ei := congrArg Complex.im eq
  simp only [add_re, mul_re, mul_im, ofReal_re, ofReal_im, add_im, one_re, one_im,
    I_re,I_im, zero_re, zero_im, zero_mul, mul_zero, add_zero, zero_add, sub_zero,
    one_mul, inv_re, inv_im, ← show N=normSq w from rfl, ← show J=normSq s from rfl,
    wr,wi] at er ei
  field_simp [jp.ne',np.ne'] at er ei
  have er' : (J+r)*N = a*J*(b-J) := by
    apply (mul_left_cancel₀ sh : s.re*_ = s.re*_ → _)
    linear_combination er + a*J*s.re*(sub_eq_zero.mpr jform)
  have ei' : s.im*((J-r)*N-a*J*(J+b))+t*N*J=0 := by
    linear_combination ei - a*J*s.im*(sub_eq_zero.mpr jform)
  obtain ⟨neg,sec⟩ := geometry s.re s.im a b r t J N jform jp np ha hb hr ht er' ei'
  change w⁻¹.re < 0 ∧ w⁻¹.im^2 < 3*w⁻¹.re^2
  rw [inv_re, inv_im, wr, wi]
  refine ⟨div_neg_of_neg_of_pos neg np,?_⟩
  rw [div_pow,div_pow,neg_sq,← mul_div_assoc]
  exact (div_lt_div_iff_of_pos_right (sq_pos_of_pos np)).mpr sec

private theorem value_positive (a b x : ℝ) (ha : 0≤a) (hb : 0≤b) (hx : 0≤x) (n : ℕ) :
    0 < value a b x n := by
  induction n using Nat.twoStepInduction with
  | zero => dsimp [value]; positivity
  | one => dsimp [value]; positivity
  | more n h₀ h₁ => simp only [value]; positivity

/-- Root location for every length, with possibly different spine and tooth weights. -/
theorem roots_in_sector (a b : ℝ) (ha : 0<a) (hb : 2≤b) (n : ℕ) (z : ℂ)
    (root : aeval z (poly a b n)=0) : Sector z := by
  have eq : value (a:ℂ) (b:ℂ) z n=0 := by
    change (aeval z).toRingHom (value (C a) (C b) X n)=0 at root
    simpa [map_value] using root
  by_cases realz : z.im=0
  · lift z to ℝ using realz
    have zero : ((value a b z n:ℝ):ℂ)=0 := by
      change Complex.ofRealHom (value a b z n) = 0
      rw [map_value]; exact eq
    have neg : z<0 := by
      apply lt_of_not_ge
      intro hx
      exact (ne_of_gt (value_positive a b z ha.le (show 0≤b by linarith) hx n)) (Complex.ofReal_eq_zero.mp zero)
    exact ⟨neg,by change (0:ℝ)^2 < 3*z^2; nlinarith only [sq_pos_of_ne_zero neg.ne]⟩
  have nz : z ≠ 0 := by intro e; exact realz (by rw [e]; rfl)
  obtain ⟨s,hs⟩ := IsAlgClosed.exists_pow_nat_eq ((b:ℂ)+z⁻¹) (n:=2) (by decide)
  have w : s^2-(b:ℂ)=z⁻¹ := by rw [hs]; ring
  have wi : (s^2-(b:ℂ)).im ≠ 0 := by rw [w, inv_im]; exact div_ne_zero (neg_ne_zero.mpr realz) ((normSq_pos.mpr nz).ne')
  have sn : s≠0 := by intro h; exact wi (by simp [h])
  have vn : 1+(b:ℂ)*z ≠ 0 := by
    have e : 1+(b:ℂ)*z=z*s^2 := by rw [hs]; field_simp; ring
    rw [e]; exact mul_ne_zero nz (pow_ne_zero _ sn)
  rw [scaled _ _ _ _ nz sn hs] at eq
  have ef := (mul_eq_zero.mp eq).resolve_left (mul_ne_zero vn (pow_ne_zero _ (mul_ne_zero nz sn)))
  cases n with
  | zero =>
    have er : (1:ℂ)+(b+1)*z=0 := by simpa [poly,value] using
      (show value (a:ℂ) (b:ℂ) z 0=0 from by simpa only [scaled _ _ _ _ nz sn hs] using eq)
    have ei := congrArg Complex.im er
    simp [mul_im] at ei
    rcases ei with h|h
    · exfalso; linarith
    · exact (realz h).elim
  | succ n =>
    obtain ⟨r,t,hr,ht,rel⟩ := quotient _ _ n ef
    have e := scalar a b r t s ha hb hr ht (by simpa [w] using rel) wi
    simpa [w] using e

/-- The coefficient sequence with zero extension in both directions. -/
def cf (p : ℝ[X]) (i : ℤ) : ℝ := if i<0 then 0 else p.coeff i.toNat
def Toeplitz (p : ℝ[X]) : Prop :=
  ∀ (i j k l : ℤ), i≤j → k≤l → cf p (l-i)*cf p (k-j) ≤ cf p (k-i)*cf p (l-j)

private def three (a b c : ℝ) (f : ℤ → ℝ) (k : ℤ) := a*f k+b*f (k-1)+c*f (k-2)

private theorem three_order (f g : ℤ → ℝ)
    (ord : ∀ i j, i≤j → 0≤ f i*g j-f j*g i)
    (a b c : ℝ) (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) (disc : 0≤b*b-a*c)
    (k l : ℤ) (hkl : k≤l) :
    0 ≤ three a b c f k * three a b c g l - three a b c f l * three a b c g k := by
  rcases eq_or_lt_of_le hkl with rfl|hlt
  · simp
  let D := fun x y => f x*g y-f y*g x
  by_cases near : l=k+1
  · subst l
    have hn : (k+1)-1=k := by omega
    have hm : (k+1)-2=k-1 := by omega
    calc
      0 ≤ a*a*D k (k+1) + (b*b-a*c)*D (k-1) k + b*a*D (k-1) (k+1) +
          c*a*D (k-2) (k+1) + c*b*D (k-2) k + c*c*D (k-2) (k-1) := by
        have h (x y : ℤ) (hxy : x≤y) : 0≤D x y := ord x y hxy
        have h₁ := h k (k+1) (by omega)
        have h₂ := h (k-1) k (by omega)
        have h₃ := h (k-1) (k+1) (by omega)
        have h₄ := h (k-2) (k+1) (by omega)
        have h₅ := h (k-2) k (by omega)
        have h₆ := h (k-2) (k-1) (by omega)
        positivity
      _ = _ := by dsimp [three,D]; rw [hn,hm]; ring
  · have far : k ≤ l-2 := by omega
    have block (x : ℤ) (hx : x≤k) :
        0 ≤ f x*three a b c g l - three a b c f l*g x := by
      have h₀ := ord x l (by omega)
      have h₁ := ord x (l-1) (by omega)
      have h₂ := ord x (l-2) (by omega)
      unfold three
      nlinarith only [mul_nonneg ha h₀,mul_nonneg hb h₁,mul_nonneg hc h₂]
    have h₀ := block k le_rfl
    have h₁ := block (k-1) (by omega)
    have h₂ := block (k-2) (by omega)
    change 0≤(a*f k+b*f (k-1)+c*f (k-2))*three a b c g l-
      three a b c f l*(a*g k+b*g (k-1)+c*g (k-2))
    nlinarith only [mul_nonneg ha h₀,mul_nonneg hb h₁,mul_nonneg hc h₂]

private theorem cf_add (p q : ℝ[X]) (i : ℤ) : cf (p+q) i=cf p i+cf q i := by
  by_cases h : i<0 <;> simp [cf,h]
private theorem cf_scale (a : ℝ) (p : ℝ[X]) (i : ℤ) : cf (C a*p) i=a*cf p i := by
  by_cases h : i<0 <;> simp [cf,h,coeff_C_mul]
private theorem cf_shift (p : ℝ[X]) (i : ℤ) : cf (X*p) i=cf p (i-1) := by
  by_cases h : i≤0
  · by_cases z : i=0
    · simp [z,cf]
    · simp [cf,show i<0 by omega,show i-1<0 by omega]
  · simp only [cf, if_neg (show ¬i<0 by omega),if_neg (show ¬i-1<0 by omega)]
    rw [show i.toNat=(i-1).toNat+1 by omega,coeff_X_mul]

private theorem shape (p : ℝ[X]) (a b c : ℝ) (i : ℤ) :
    cf ((C a+C b*X+C c*X^2)*p) i = three a b c (cf p) i := by
  have eq : (C a+C b*X+C c*X^2)*p=C a*p+C b*(X*p)+C c*(X*(X*p)) := by ring
  rw [eq]; simp only [cf_add,cf_scale,cf_shift,three,sub_sub]
  norm_num

private theorem extend {p : ℝ[X]} (hp : Toeplitz p) (a b c : ℝ)
    (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) (hd : 0≤b*b-a*c) :
    Toeplitz ((C a+C b*X+C c*X^2)*p) := by
  intro i j k l hij hkl
  simp only [shape]
  have h := three_order (fun z => cf p (z-i)) (fun z => cf p (z-j))
    (fun x y h => sub_nonneg.mpr (hp i j x y hij h)) a b c ha hb hc hd k l hkl
  apply sub_nonneg.mp
  simpa only [three, sub_right_comm k, sub_right_comm l] using h

private theorem constant_tp (a : ℝ) : Toeplitz (C a) := by
  have h (i : ℤ) : cf (C a) i = if i=0 then a else 0 := by
    by_cases z : i<0
    · simp [cf,z,show i≠0 by omega]
    · simp [cf,z,coeff_C,show (i.toNat=0) ↔ i=0 by omega]
  intro i j k l hij hkl
  simp only [h]
  split_ifs <;> first | omega | nlinarith [sq_nonneg a]

private def delta (p : ℝ[X]) (i : ℤ) :=
  cf p i*cf p i - cf p (i-1)*cf p (i+1)
def StrictCoefficients (p : ℝ[X]) := ∀ k : ℕ, k≤p.natDegree → 0<delta p k

private theorem delta_nn {p : ℝ[X]} (h : Toeplitz p) (i : ℤ) : 0≤delta p i := by
  have t := h 0 1 i (i+1) (by decide) (by omega)
  simpa [delta,sub_nonneg,mul_comm] using t

private theorem delta_lower {p : ℝ[X]} (h : Toeplitz p) (a b c : ℝ)
    (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) (k : ℤ) :
    a^2*delta p k+(b^2-a*c)*delta p (k-1)+c^2*delta p (k-2) ≤
    delta ((C a+C b*X+C c*X^2)*p) k := by
  have minor (i j : ℤ) (le : i≤j) := h 0 1 i j (by decide) le
  have m₁ := minor (k-1) (k+1) (by omega)
  have m₂ := minor (k-2) (k+1) (by omega)
  have m₃ := minor (k-2) k (by omega)
  simp only [sub_zero,add_sub_cancel_right] at m₁ m₂ m₃
  simp only [delta,shape,three]
  have e₁ : k-1-1=k-2 := by omega
  have e₂ : k-1-2=k-3 := by omega
  have e₃ : k-2-1=k-3 := by omega
  have e₄ : k+1-2=k-1 := by omega
  have e₅ : k-2+1=k-1 := by omega
  simp only [e₁,e₂,e₃,e₄,e₅,add_sub_cancel_right,sub_add_cancel] at *
  nlinarith only [mul_le_mul_of_nonneg_left m₁ (mul_nonneg ha hb),
    mul_le_mul_of_nonneg_left m₂ (mul_nonneg ha hc),
    mul_le_mul_of_nonneg_left m₃ (mul_nonneg hb hc)]

private theorem strict_extend {p : ℝ[X]} (h : Toeplitz p) (hs : StrictCoefficients p)
    (a b c : ℝ) (ha : 0<a) (hb : 0≤b) (hc : 0≤c) (hd : 0 < b^2-a*c) :
    StrictCoefficients ((C a+C b*X+C c*X^2)*p) := by
  intro k hk
  apply lt_of_lt_of_le _ (delta_lower h a b c ha.le hb hc k)
  have e₀ := delta_nn h (k:ℤ)
  have e₁ := delta_nn h ((k:ℤ)-1)
  have e₂ := delta_nn h ((k:ℤ)-2)
  by_cases first : k≤p.natDegree
  · have f := hs k first
    positivity
  by_cases mid : k=p.natDegree+1
  · have idx : (k:ℤ)-1=(p.natDegree:ℤ) := by omega
    rw [idx]; have f := hs _ le_rfl; positivity
  have cpos : 0<c := by
    apply lt_of_le_of_ne hc
    intro zero
    rw [← zero] at hk
    simp only [map_zero,zero_mul,add_zero] at hk
    have bd : (C a+C b*X).natDegree≤1 := by compute_degree
    have de := natDegree_mul_le (p := C a+C b*X) (q := p)
    omega
  have bd : (C a+C b*X+C c*X^2).natDegree≤2 := by compute_degree
  have bound := natDegree_mul_le (p := C a+C b*X+C c*X^2) (q := p)
  have idx : (k:ℤ)-2=(p.natDegree:ℤ) := by omega
  rw [idx]; have f := hs _ le_rfl; positivity

private theorem strict_constant (x : ℝ) (hx : x≠0) : StrictCoefficients (C x) := by
  intro k hk
  have kz : k=0 := by simpa using hk
  subst k
  simpa [delta,cf,coeff_C,pow_two] using (mul_self_pos.mpr hx)


/-- The order-two sector criterion via linear and conjugate-quadratic factors. -/
theorem sector_shape (p : ℝ[X]) (H : ∀ z : ℂ, aeval z p=0 → Sector z) : Toeplitz p ∧ StrictCoefficients p := by
  induction p using (measure (fun f : ℝ[X] => f.natDegree)).wf.induction with
  | h p ih =>
    by_cases hd : p.natDegree=0
    · have eq := eq_C_of_natDegree_eq_zero hd
      have nz : p.coeff 0≠0 := by
        intro z; have bad := (H 0 (by rw [eq,z]; simp)).1; simp at bad
      rw [eq]; exact ⟨constant_tp _, strict_constant _ nz⟩
    have pn : p≠0 := fun e => hd (by simp [e])
    have deg : p.degree ≠ 0 := by
      rw [degree_eq_natDegree pn]; exact_mod_cast hd
    obtain ⟨z,hz⟩ := IsAlgClosed.exists_aeval_eq_zero ℂ p deg
    obtain ⟨neg,ang⟩ := H z hz
    have descend (v q : ℝ[X]) (eq : p=v*q) (vd : 0<v.natDegree) : Toeplitz q ∧ StrictCoefficients q := by
      have vn : v≠0 := fun e => by simp [e] at vd
      have qn : q≠0 := fun e => pn (by rw [eq,e,mul_zero])
      apply ih q
      · change q.natDegree < p.natDegree
        rw [eq,natDegree_mul vn qn]; omega
      · intro y hy; apply H; simp [eq,hy]
    by_cases realz : z.im=0
    · lift z to ℝ using realz
      have root : p.eval z=0 := by
        erw [aeval_ofReal] at hz; exact Complex.ofReal_eq_zero.mp hz
      obtain ⟨q,eq⟩ := (dvd_iff_isRoot.mpr (show p.IsRoot z from root))
      have tp := descend _ _ eq (by rw [natDegree_X_sub_C]; decide)
      have et := strict_extend tp.1 tp.2 (-z) 1 0 (by simpa using neg) (by norm_num) le_rfl (by norm_num)
      have ew := extend tp.1 (-z) 1 0 (by simpa using neg.le) (by norm_num) le_rfl (by simp)
      rw [eq]; have both := And.intro ew et
      convert both using 2 <;> congr 1 <;> simp only [map_neg, map_zero, map_one, zero_mul, one_mul, add_zero] <;> ring
    · obtain ⟨q,eq⟩ := p.quadratic_dvd_of_aeval_eq_zero_im_ne_zero hz realz
      have vd : (X^2-C (2*z.re)*X+C (‖z‖^2):ℝ[X]).natDegree=2 := by compute_degree!
      have tp := descend _ _ eq (by rw [vd]; decide)
      have nc : ‖z‖^2=z.re^2+z.im^2 := by rw [Complex.sq_norm,normSq_apply]; ring
      have et := strict_extend tp.1 tp.2 (‖z‖^2) (-(2*z.re)) 1 (by rw [nc]; nlinarith [sq_pos_of_ne_zero realz,sq_nonneg z.re]) (by linarith) (by norm_num) (by rw [nc]; nlinarith only [ang])
      have ew := extend tp.1 (‖z‖^2) (-(2*z.re)) 1 (sq_nonneg _) (by linarith)
        (by norm_num) (by rw [nc]; nlinarith only [ang])
      rw [eq]; have both := And.intro ew et
      convert both using 2 <;> congr 1 <;> simp only [map_neg, map_zero, map_one, zero_mul, one_mul, add_zero] <;> ring

theorem sector_toeplitz (p : ℝ[X]) (H : ∀ z : ℂ, aeval z p=0 → Sector z) : Toeplitz p :=
  (sector_shape p H).1

theorem log_concave (a b : ℝ) (ha : 0<a) (hb : 2≤b) (n k : ℕ) :
    let p := poly a b n
    p.coeff k*p.coeff (k+2) ≤ p.coeff (k+1)^2 := by
  have h := sector_toeplitz _ (roots_in_sector a b ha hb n) 0 1 ((k:ℤ)+1) ((k:ℤ)+2)
    (by decide) (by omega)
  dsimp only
  have e₁ : (k:ℤ)+1-1 = k := by omega
  have e₂ : (k:ℤ)+2-1 = k+1 := by omega
  simpa [cf, e₁, e₂, mul_comm, pow_two] using h


/-- A strong independent set encoded from the last joint. The Boolean records
whether that joint is selected. Each optional private vertex has a distinct label. -/
def Config (a b : ℕ) : ℕ → Bool → Type
  | 0, false => Option (Fin b)
  | 0, true => Unit
  | n+1, false => Option (Fin b) × ((Option (Fin a) × Config a b n false) ⊕ Config a b n true)
  | n+1, true => Config a b n false

private def configsFinite (a b : ℕ) : (n : ℕ) → (v : Bool) → Fintype (Config a b n v)
  | 0, false => inferInstanceAs (Fintype (Option (Fin b)))
  | 0, true => inferInstanceAs (Fintype Unit)
  | n+1, false => by
    letI := configsFinite a b n false
    letI := configsFinite a b n true
    exact inferInstanceAs (Fintype (Option (Fin b) × ((Option (Fin a) × Config a b n false) ⊕ Config a b n true)))
  | n+1, true => configsFinite a b n false

attribute [local instance] configsFinite

private def picked {m : ℕ} : Option (Fin m) → ℕ
  | none => 0
  | some _ => 1

def cardinal (a b : ℕ) : (n : ℕ) → (v : Bool) → Config a b n v → ℕ
  | 0, false, tooth => picked tooth
  | 0, true, _ => 1
  | n+1, false, (tooth, side) =>
    picked tooth + side.elim (fun (edge, rest) => picked edge + cardinal a b n false rest)
      (cardinal a b n true)
  | n+1, true, rest => 1+cardinal a b n false rest

private def gen {α : Type} [Fintype α] (size : α → ℕ) : ℝ[X] := ∑ s, X ^ size s

private theorem gen_option (m : ℕ) : gen (@picked m) = 1 + C (m:ℝ)*X := by
  simp [gen,Fintype.sum_option,picked,nsmul_eq_mul]

private theorem gen_prod {α β : Type} [Fintype α] [Fintype β] (f : α → ℕ) (g : β → ℕ) :
    gen (fun v : α × β => f v.1+g v.2) = gen f*gen g := by
  simp [gen,Fintype.sum_prod_type,pow_add,Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]

private theorem gen_sum {α β : Type} [Fintype α] [Fintype β] (f : α → ℕ) (g : β → ℕ) :
    gen (Sum.elim f g) = gen f + gen g := by simp [gen,Fintype.sum_sum_type]

private def part (a b n : ℕ) (v : Bool) := gen (cardinal a b n v)

private theorem part_skip (a b n : ℕ) : part a b (n+1) false =
    (1+C (b:ℝ)*X)*((1+C (a:ℝ)*X)*part a b n false+part a b n true) := by
  change gen (fun v : Option (Fin b) × ((Option (Fin a) × Config a b n false) ⊕ Config a b n true) =>
    picked v.1 + Sum.elim (fun y => picked y.1 + cardinal a b n false y.2) (cardinal a b n true) v.2) = _
  rw [gen_prod,gen_sum,gen_prod,gen_option,gen_option]; rfl

private theorem part_take (a b n : ℕ) : part a b (n+1) true = X*part a b n false := by
  change (∑ y : Config a b n false, (X:ℝ[X])^(1+cardinal a b n false y)) = _
  simp [part,gen,pow_add,Finset.mul_sum]

private def total (a b n : ℕ) := part a b n false+part a b n true

private theorem parts_eq (a b n : ℕ) : total a b n = poly a b n := by
  have s₀ : part a b 0 false = 1+C (b:ℝ)*X := gen_option _
  have t₀ : part a b 0 true = X := by
    change (∑ _ : Unit, (X:ℝ[X])^1)=X
    simp
  induction n using Nat.twoStepInduction with
  | zero => simp only [total,s₀,t₀,poly,value]; ring
  | one => simp only [total,part_skip,part_take,s₀,t₀,poly,value]; ring
  | more n h₀ h₁ =>
    change total a b (n+2) = (1+C (b:ℝ)*X)*((1+C (a:ℝ)*X)*poly a b (n+1)+X*poly a b n)
    rw [← h₀,← h₁]
    simp only [total,part_skip,part_take]; ring

/-- Exact cardinality of the finite collection of strong independent k-sets. -/
def count (a b n k : ℕ) : ℕ :=
  (Finset.univ.filter fun s : Config a b n false => cardinal a b n false s=k).card +
  (Finset.univ.filter fun s : Config a b n true => cardinal a b n true s=k).card

theorem count_coeff (a b n k : ℕ) : (count a b n k:ℝ) = (poly a b n).coeff k := by
  rw [← parts_eq]
  simp [count,total,part,gen,finset_sum_coeff,coeff_X_pow,eq_comm]

/-- Galvin--Sharpe Question 1.10(4), in the original integer counts:
uniformity ℓ = a+2, with b = a+1 private vertices per tooth. -/
theorem strong_sets_log_concave (a b n k : ℕ) (ha : 1≤a) (hb : 2≤b) :
    count a b n k * count a b n (k+2) ≤ count a b n (k+1)^2 := by
  have h := log_concave a b (by exact_mod_cast (show 0<a by omega)) (by exact_mod_cast hb) n k
  dsimp only at h
  simp_rw [← count_coeff] at h
  exact_mod_cast h

/-- The full sequence increases weakly up to a mode, then decreases weakly. -/
theorem strong_sets_unimodal (a b n : ℕ) (ha : 1≤a) (hb : 2≤b) :
    ∃ m : ℕ, (∀ k<m, count a b n k ≤ count a b n (k+1)) ∧
      ∀ k≥m, count a b n (k+1) ≤ count a b n k := by
  classical
  let p := poly a b n
  let f := count a b n
  have cross (u v : ℕ) (huv : u≤v) : f (v+1)*f u ≤ f (u+1)*f v := by
    have t := sector_toeplitz _ (roots_in_sector (a:ℝ) b (by exact_mod_cast (show 0<a by omega))
      (by exact_mod_cast hb) n) 0 1 ((u:ℤ)+1) ((v:ℤ)+1) (by decide) (by omega)
    have t' : (f (v+1):ℝ)*f u ≤ (f (u+1):ℝ)*f v := by
      dsimp [f]; simp only [count_coeff]
      simpa [cf] using t
    exact_mod_cast t'
  by_cases e : ∃ k, f (k+1)<f k
  · refine ⟨Nat.find e, fun k hk => le_of_not_gt (Nat.find_min e hk), ?_⟩
    intro k hk
    have drop := Nat.find_spec e
    have compare := cross (Nat.find e) k hk
    change f (k+1) ≤ f k
    exact le_of_mul_le_mul_right (compare.trans (Nat.mul_le_mul_right _ drop.le) |>.trans_eq (Nat.mul_comm _ _))
      (by omega : 0<f (Nat.find e))
  · refine ⟨p.natDegree, fun k _ => le_of_not_gt (fun h => e ⟨k,h⟩), ?_⟩
    intro k hk
    have z : (count a b n (k+1):ℝ)=0 := by
      rw [count_coeff]; exact coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < k+1)
    have eq : count a b n (k+1)=0 := by exact_mod_cast z
    simp [eq]


/-- Terminal joint absent/present weights of a comb, with a separate private
spine weight for each edge. The next edge has index n, starting at 0. -/
def states {R : Type*} [CommRing R] (a : ℕ → R) (b x : R) : ℕ → R × R
  | 0 => (1+b*x, x)
  | n+1 => let (p,q) := states a b x n
           ((1+b*x)*((1+a n*x)*p+q),x*p)

def variablePoly (a : ℕ → ℝ) (b : ℝ) (n : ℕ) : ℝ[X] :=
  let (p,q) := states (fun i => C (a i)) (C b) X n
  p+q

private theorem map_states {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (a : ℕ → R) (b x : R) (n : ℕ) :
    (f (states a b x n).1,f (states a b x n).2) = states (fun i => f (a i)) (f b) (f x) n := by
  induction n with
  | zero => simp [states]
  | succ n ih =>
    simp only [states, ← ih, map_add, map_mul, map_one]

private def vp (a : ℕ → ℝ) (z s h : ℂ) : ℕ → ℂ × ℂ
  | 0 => (h,1)
  | n+1 => let (p,q) := vp a z s h n
           (q, (1+(a n:ℂ)*z)*s*q+p)

private theorem venergy (a : ℕ → ℝ) (ha : ∀ i, 0<a i) (z s h : ℂ) (n : ℕ) :
    let (p,q) := vp a z s h (n+1)
    ∃ S A T : ℝ, 1≤S ∧ 0<A ∧ |T|≤2*S-1-size p ∧
      q*conj p = s*(S:ℂ)+(z*s)*(A:ℂ)+h+I*(T:ℂ) := by
  induction n with
  | zero =>
    refine ⟨1,a 0,0,le_rfl,ha _,?_,?_⟩ <;> norm_num [vp,size]
    ring
  | succ n ih =>
    obtain ⟨p,q,hp⟩ : ∃ p q, vp a z s h (n+1)=(p,q) := ⟨_,_,rfl⟩
    rw [hp] at ih
    obtain ⟨S,A,T,hS,hA,hT,eq⟩ := ih
    change ∃ S A T : ℝ, 1≤S ∧ 0<A ∧ |T|≤2*S-1-size (vp a z s h (n+1)).2 ∧
      ((1+(a (n+1):ℂ)*z)*s*(vp a z s h (n+1)).2+(vp a z s h (n+1)).1)*
        conj (vp a z s h (n+1)).2 = s*(S:ℂ)+(z*s)*(A:ℂ)+h+I*(T:ℂ)
    rw [hp]
    let e := (p*conj q).im
    have eb : |2*e| ≤ size p+size q := by
      dsimp [e,size]; rw [abs_le]
      constructor <;> nlinarith [sq_nonneg (p.re-q.im),sq_nonneg (p.im+q.re),
        sq_nonneg (p.re+q.im),sq_nonneg (p.im-q.re)]
    have swap : p*conj q = q*conj p + I*((2*e:ℝ):ℂ) := by
      dsimp [e]; apply Complex.ext <;> simp [mul_re,mul_im] <;> ring
    refine ⟨S+size q, A+a (n+1)*size q,T+2*e,by linarith [size_nn q],
      add_pos_of_pos_of_nonneg hA (mul_nonneg (ha _).le (size_nn _)),?_,?_⟩
    · exact (abs_add_le ..).trans (by linarith [eb,hT])
    · rw [add_mul, mul_assoc, mul_bar, swap, eq]; push_cast; ring

private theorem state_scale (a : ℕ → ℝ) (b z s : ℂ) (hz : z≠0) (hs : s≠0)
    (sq : s^2=b+z⁻¹) (n : ℕ) :
    let v := 1+b*z
    let d := z*s
    let (p,q) := vp a z s s⁻¹ n
    states (fun i => (a i:ℂ)) b z n = (v*d^n*q,v*d^n*s⁻¹*p) := by
  have veq : 1+b*z=z*s^2 := by rw [sq]; field_simp; ring
  induction n with
  | zero => simp only [states,vp,pow_zero,mul_one]; rw [veq]; congr 1; field_simp; exact Or.inl (by ring)
  | succ n ih =>
    simp only [states,vp,ih,pow_succ]
    rw [veq]; congr 1 <;> field_simp <;> ring

/-- The same sector contains every zero with arbitrarily varying positive
spine weights and a common tooth weight at least two. -/
theorem variable_roots (a : ℕ → ℝ) (ha : ∀ i, 0<a i) (b : ℝ) (hb : 2≤b)
    (n : ℕ) (z : ℂ) (root : aeval z (variablePoly a b n)=0) : Sector z := by
  let f : ℝ[X] →+* ℂ := (aeval z).toRingHom
  have map := map_states f (fun i => C (a i)) (C b) X n
  change f ((states (fun i => C (a i)) (C b) X n).1+(states (fun i => C (a i)) (C b) X n).2)=0 at root
  rw [map_add] at root
  have eq := congrArg (fun p : ℂ × ℂ => p.1+p.2) map
  simp [f] at eq
  have zr : (states (fun i => (a i:ℂ)) (b:ℂ) z n).1+(states (fun i => (a i:ℂ)) (b:ℂ) z n).2=0 :=
    eq.symm.trans root
  by_cases rz : z.im=0
  · lift z to ℝ using rz
    have neg : z<0 := by
      apply lt_of_not_ge; intro hx
      have hp (k : ℕ) : 0<(states a b z k).1 ∧ 0≤(states a b z k).2 := by
        induction k with
        | zero => simp only [states]; exact ⟨by nlinarith [mul_nonneg (by linarith : 0≤b) hx],hx⟩
        | succ k ih =>
          simp only [states]; obtain ⟨l,r⟩ := ih
          have ba : 0≤b := by linarith
          have ak := ha k
          constructor <;> positivity
      have m := congrArg (fun p : ℂ × ℂ => p.1+p.2) (map_states Complex.ofRealHom a b z n)
      simp only [Complex.ofRealHom_eq_coe] at m
      rw [← m, ← Complex.ofReal_add, Complex.ofReal_eq_zero] at zr
      linarith [(hp n).1,(hp n).2]
    exact ⟨neg,by change (0:ℝ)^2 < 3*z^2; nlinarith only [sq_pos_of_ne_zero neg.ne]⟩
  have nz : z≠0 := by intro e; exact rz (by rw [e]; rfl)
  obtain ⟨s,sq⟩ := IsAlgClosed.exists_pow_nat_eq ((b:ℂ)+z⁻¹) (n:=2) (by decide)
  have w : s^2-(b:ℂ)=z⁻¹ := by rw [sq]; ring
  have wi : (s^2-(b:ℂ)).im≠0 := by rw [w,inv_im]; exact div_ne_zero (neg_ne_zero.mpr rz) (normSq_pos.mpr nz).ne'
  have sn : s≠0 := by intro h; exact wi (by simp [h])
  cases n with
  | zero =>
    have e := congrArg Complex.im zr
    simp [states,mul_im] at e
    exact False.elim (by rcases mul_eq_zero.mp (show (b+1)*z.im=0 by linarith) with h|h
                         · linarith
                         · exact rz h)
  | succ n =>
    have veq : 1+(b:ℂ)*z=z*s^2 := by rw [sq]; field_simp; ring
    have vn : 1+(b:ℂ)*z≠0 := by rw [veq]; exact mul_ne_zero nz (pow_ne_zero _ sn)
    rw [state_scale _ _ _ _ nz sn sq] at zr
    obtain ⟨p,q,hp⟩ : ∃ p q, vp a z s s⁻¹ (n+1)=(p,q) := ⟨_,_,rfl⟩
    rw [hp] at zr
    dsimp only at zr
    rw [mul_assoc ((1+(b:ℂ)*z)*(z*s)^(n+1)), ← mul_add] at zr
    have ze := (mul_eq_zero.mp zr).resolve_left (mul_ne_zero vn (pow_ne_zero _ (mul_ne_zero nz sn)))
    have ke := venergy a ha z s s⁻¹ n
    rw [hp] at ke
    obtain ⟨S,A,T,hS,hA,hT,en⟩ := ke
    have he := congrArg (fun u : ℂ => u*conj p) ze
    dsimp at he
    rw [add_mul,mul_assoc,mul_bar,en] at he
    have pos : 0<S := by linarith
    have rel : (1+((A/S:ℝ):ℂ)*z)*s+s⁻¹*(((1+size p)/S:ℝ):ℂ)+I*((T/S:ℝ):ℂ)=0 := by
      have cs : (S:ℂ)≠0 := Complex.ofReal_ne_zero.mpr pos.ne'
      push_cast
      calc
        _ = (s*(S:ℂ)+(z*s)*(A:ℂ)+s⁻¹*(1+(size p:ℂ))+I*(T:ℂ))/(S:ℂ) := by
          field_simp [cs,sn]; ring
        _ = 0 := by
          apply div_eq_zero_iff.mpr; left; linear_combination he
    have ht : |T/S|≤2 := by rw [abs_div,abs_of_pos pos,div_le_iff₀ pos]; linarith [size_nn p]
    have ans := scalar (A/S) b ((1+size p)/S) (T/S) s (div_pos hA pos) hb
      (div_nonneg (by linarith [size_nn p]) pos.le) ht (by simpa [w] using rel) wi
    simpa [w] using ans

theorem variable_log_concave (a : ℕ → ℝ) (ha : ∀ i, 0<a i) (b : ℝ) (hb : 2≤b) (n k : ℕ) :
    let p := variablePoly a b n
    p.coeff k*p.coeff (k+2) ≤ p.coeff (k+1)^2 := by
  have h := sector_toeplitz _ (variable_roots a ha b hb n) 0 1 ((k:ℤ)+1) ((k:ℤ)+2)
    (by decide) (by omega)
  dsimp only; simpa [cf, mul_comm, pow_two] using h

theorem variable_strict (a : ℕ → ℝ) (ha : ∀ i, 0<a i) (b : ℝ) (hb : 2≤b) (n k : ℕ)
    (hk : k+1 ≤ (variablePoly a b n).natDegree) :
    let p := variablePoly a b n
    p.coeff k * p.coeff (k+2) < p.coeff (k+1)^2 := by
  have h := (sector_shape _ (variable_roots a ha b hb n)).2 (k+1) hk
  dsimp only; simpa [delta,cf,sub_pos,pow_two] using h

/-- Strict inequalities throughout the support of the strong independent-set counts. -/
theorem strong_sets_strict (a b n k : ℕ) (ha : 1≤a) (hb : 2≤b) (hk : 0 < count a b n (k+1)) :
    count a b n k * count a b n (k+2) < count a b n (k+1)^2 := by
  have nz : (poly a b n).coeff (k+1)≠0 := by rw [← count_coeff]; exact_mod_cast hk.ne'
  have bound := le_natDegree_of_ne_zero nz
  have p := (sector_shape _ (roots_in_sector (a:ℝ) b (by exact_mod_cast (show 0<a by omega))
    (by exact_mod_cast hb) n)).2 (k+1) bound
  have t : ((count a b n k:ℝ) * count a b n (k+2)) < (count a b n (k+1):ℝ)^2 := by
    simp only [count_coeff]; simpa [delta,cf,sub_pos,pow_two] using p
  exact_mod_cast t

/-- Uniformity in the notation C_(n,ℓ) of the published question. -/
theorem question_1_10_4 (ℓ n : ℕ) (hℓ : 3≤ℓ) :
    let c := count (ℓ-2) (ℓ-1) n
    (∀ k, 0<c (k+1) → c k*c (k+2)<c (k+1)^2) ∧
      ∃ m, (∀ k<m, c k≤c (k+1)) ∧ ∀ k≥m, c (k+1)≤c k := by
  exact ⟨fun k => strong_sets_strict _ _ _ k (by omega) (by omega),
    strong_sets_unimodal _ _ _ (by omega) (by omega)⟩

end
end Hypercomb

#print axioms Hypercomb.count_coeff
#print axioms Hypercomb.roots_in_sector
#print axioms Hypercomb.strong_sets_log_concave
#print axioms Hypercomb.strong_sets_strict
#print axioms Hypercomb.strong_sets_unimodal
#print axioms Hypercomb.variable_roots
#print axioms Hypercomb.variable_strict
#print axioms Hypercomb.question_1_10_4

import AffineBV
open Finset Classical
namespace EgyptianWindow.AffineCRT

/-- Using the left-closed interval for t puts at+1 in an exact dyadic
interval for primes, including when a=1. -/
theorem image_dyadic (a X Y q r : ℕ) (ha : 0<a) :
    (((Ico X Y).filter fun n => n ≡ r [MOD q] ∧ (a*n+1).Prime).image (fun n => a*n+1)) =
    (Ioc (a*X) (a*Y)).filter fun p => p ≡ a*r+1 [MOD a*q] ∧ p.Prime := by
  ext p
  simp only [mem_image,mem_filter,mem_Ioc,mem_Ico]
  constructor
  · rintro ⟨n,⟨⟨lo,up⟩,hr,hp⟩,rfl⟩
    exact ⟨⟨by have := Nat.mul_le_mul_left a lo; omega,Nat.mul_lt_mul_of_pos_left up ha⟩,
      (hr.mul_left' a).add_right 1,hp⟩
  · rintro ⟨⟨lo,up⟩,hr,hp⟩
    have hm : p ≡ 1 [MOD a] := (hr.of_dvd (dvd_mul_right ..)).trans Nat.ModEq.modulus_mul_add
    obtain ⟨n,hn⟩ := (Nat.modEq_iff_dvd' hp.pos).mp hm.symm
    have eqn : a*n+1=p := by omega
    rw [←eqn] at lo up hr hp
    exact ⟨n,⟨⟨Nat.le_of_mul_le_mul_left (by omega : a*X ≤ a*n) ha,
      (Nat.mul_lt_mul_left ha).mp (by omega)⟩,
      Nat.ModEq.mul_left_cancel' ha.ne' (hr.add_right_cancel' 1),hp⟩,eqn⟩

def intervalCount (x y : ℕ) := ((Ioc x y).filter Nat.Prime).card

noncomputable def intervalClass (x y q : ℕ) (r : ZMod q) :=
  ((Ioc x y).filter fun p : ℕ => p.Prime ∧ (p : ZMod q)=r).card

/-- Same formula as Nat.primeCountingIocError from PrimeGapsLib. -/
noncomputable def intervalError (x y q : ℕ) : ℝ :=
  1 + ⨆ r : (ZMod q)ˣ, |(intervalClass x y q r : ℝ)-(intervalCount x y : ℝ)/q.totient|

def targetPrimes (m N : ℕ) := (Ico N (2*N)).filter fun n => (m*n+1).Prime

noncomputable def dyadicErr (F : Finset ℕ) (W m N : ℕ) (D : ℕ → ℕ) : ℝ :=
  if DisjointModuli F D ∧ D m=1 then intervalError (m*N) (2*(m*N)) (m*Modulus F W D) else 0

theorem dyadic_row {F : Finset ℕ} {W N m : ℕ} {D : ℕ → ℕ} (wp : 0<W)
    (cw : Covered F W) (ap : ∀ a ∈ F, 0<a) (hm : m ∈ F)
    (dp : ∀ a ∈ F, 0<D a) (cop : ∀ a ∈ F, (D a).Coprime W) (cut : D m ≤ N) :
    |countRow (targetPrimes m N) F W D -
      primeMain F W m ((intervalCount (m*N) (2*(m*N)):ℝ)/m) D| ≤ dyadicErr F W m N D := by
  have mp := ap m hm
  by_cases active : DisjointModuli F D ∧ D m=1
  · obtain ⟨r,hr⟩ := class_of_disjoint F W D dp
      (fun a ha => slope_unit cw ha (ap a ha) (cop a ha)) cop active.1
    let Q := Modulus F W D
    have qp : 0<Q := Nat.mul_pos wp (prod_pos dp)
    have : NeZero (m*Q) := ⟨(Nat.mul_pos mp qp).ne'⟩
    have red := reduced cw cop ((hr r).mpr Nat.ModEq.rfl) hm active.2
    let u := ZMod.unitOfCoprime (m*r+1) red
    have hu : (u : ZMod (m*Q)) = m*r+1 := by simp [u]
    have phi : (m*Q).totient=m*Q.totient := totient_scale m Q mp.ne' qp.ne' (by
      intro p hp
      obtain ⟨prime,dv,_⟩ := Nat.mem_primeFactors.mp hp
      exact Nat.mem_primeFactors.mpr ⟨prime,(cw m hm p prime (Nat.le_of_dvd mp dv)).trans
        (dvd_mul_right W _),qp.ne'⟩)
    have setEq : (targetPrimes m N).filter (Row F W D) =
        (Ico N (2*N)).filter fun n => n ≡ r [MOD Q] ∧ (m*n+1).Prime := by
      ext n; simp [targetPrimes,Q,hr]; tauto
    have inj : Function.Injective (fun n : ℕ => m*n+1) := fun _ _ h =>
      Nat.eq_of_mul_eq_mul_left mp (Nat.add_right_cancel h)
    have count := congrArg card (image_dyadic m N (2*N) Q r mp)
    rw [card_image_of_injective _ inj,←setEq,show m*(2*N)=2*(m*N) by ring] at count
    have rightSet : ((Ioc (m*N) (2*(m*N))).filter fun p =>
        p ≡ m*r+1 [MOD m*Q] ∧ p.Prime) =
        ((Ioc (m*N) (2*(m*N))).filter fun p : ℕ => p.Prime ∧ (p : ZMod (m*Q))=u) := by
      ext p; rw [hu]; simp only [mem_filter]
      rw [←Nat.cast_one (R := ZMod (m*Q)),←Nat.cast_mul,←Nat.cast_add,
        ZMod.natCast_eq_natCast_iff]; tauto
    rw [rightSet] at count
    let g (v : (ZMod (m*Q))ˣ) := |(intervalClass (m*N) (2*(m*N)) (m*Q) v : ℝ) -
        (intervalCount (m*N) (2*(m*N)) : ℝ)/(m*Q).totient|
    have sup : g u ≤ ⨆ v, g v := le_ciSup (f := g) (Set.Finite.bddAbove (Set.finite_range _)) u
    simp only [dyadicErr,primeMain,if_pos active,countRow,count]
    change |(intervalClass (m*N) (2*(m*N)) (m*Q) u : ℝ) - _| ≤ 1+⨆ v, g v
    rw [div_div,←Nat.cast_mul,←phi]
    exact sup.trans (by linarith)
  · have none : (targetPrimes m N).filter (Row F W D) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro n hn
      obtain ⟨h,row⟩ := mem_filter.mp hn
      obtain ⟨hr,prime⟩ := mem_filter.mp h
      have low := (mem_Ico.mp hr).1
      have bound : n ≤ m*n := by simpa using Nat.mul_le_mul_right n mp
      exact active ⟨disjoint_of_row cw cop row,((Nat.dvd_prime prime).mp (row.2 m hm)).resolve_right
        (by omega)⟩
    simp [none,countRow,primeMain,dyadicErr,active]

theorem dyadic_moment {ι : Type*} (F : Finset ℕ) (W m N : ℕ) (L : Finset ι)
    (d : ι → ℕ → ℕ) (w : ι → ℝ)
    (cw : Covered F W) (wp : 0<W) (hm : m ∈ F) (ap : ∀ a ∈ F, 0<a)
    (dp : ∀ i ∈ L, ∀ a ∈ F, 0<d i a) (cop : ∀ i ∈ L, ∀ a ∈ F, (d i a).Coprime W)
    (cut : ∀ i ∈ L, ∀ j ∈ L, blocks (d i) (d j) m ≤ N) :
    |moment (targetPrimes m N) F W L d w -
      quadratic L d w (primeMain F W m ((intervalCount (m*N) (2*(m*N)):ℝ)/m))| ≤
      quadratic L d (fun i => |w i|) (dyadicErr F W m N) := by
  rw [expand]
  apply compare
  intro i hi j hj
  exact dyadic_row wp cw ap hm
    (fun a ha => Nat.pos_of_ne_zero (Nat.lcm_ne_zero (dp i hi a ha).ne' (dp j hj a ha).ne'))
    (fun a ha => ((cop i hi a ha).mul_left (cop j hj a ha)).of_dvd_left
      (Nat.lcm_dvd (dvd_mul_right ..) (dvd_mul_left ..))) (cut i hi j hj)

#print axioms dyadic_moment
end EgyptianWindow.AffineCRT

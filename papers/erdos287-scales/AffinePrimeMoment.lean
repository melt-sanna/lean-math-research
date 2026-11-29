import AffineMoments
open Finset
open Classical
namespace EgyptianWindow.AffineCRT
open EgyptianWindow.AffineCounts

noncomputable def primeWindow (m X Y : ℕ) := (Ioc X Y).filter fun n => (m*n+1).Prime

noncomputable def primeMain (F : Finset ℕ) (W m : ℕ) (mass : ℝ) (D : ℕ → ℕ) : ℝ :=
  if DisjointModuli F D ∧ D m=1 then mass / (Modulus F W D).totient else 0

noncomputable def primeError (F : Finset ℕ) (W m X Y : ℕ) (err : ℕ → ℕ → ℝ) (D : ℕ → ℕ) : ℝ :=
  if DisjointModuli F D ∧ D m=1 then
    err (m*Y+1) (m*Modulus F W D) + err (m*X+1) (m*Modulus F W D)
  else 0

private theorem row_eligible {F : Finset ℕ} {W X Y m t : ℕ} {D : ℕ → ℕ}
    (cw : Covered F W) (cop : ∀ a ∈ F, (D a).Coprime W) (hm : m ∈ F)
    (mp : 0<m) (cut : D m ≤ X) (ht : t ∈ primeWindow m X Y) (row : Row F W D t) :
    DisjointModuli F D ∧ D m=1 := by
  obtain ⟨ht',prime⟩ := mem_filter.mp ht
  have low := (mem_Ioc.mp ht').1
  have dt := row.2 m hm
  have bound : t ≤ m*t := by simpa using Nat.mul_le_mul_right t mp
  exact ⟨disjoint_of_row cw cop row,((Nat.dvd_prime prime).mp dt).resolve_right (by omega)⟩

/-- On a compatible divisor row, the affine prime count is a difference of
ordinary prime progression counts at two scaled endpoints. -/
theorem prime_row_error {F : Finset ℕ} {W X Y m : ℕ} {D : ℕ → ℕ}
    (cw : Covered F W) (wp : 0<W) (xy : X≤Y) (hm : m ∈ F) (ap : ∀ a ∈ F, 0<a)
    (dp : ∀ a ∈ F, 0<D a) (cop : ∀ a ∈ F, (D a).Coprime W) (cut : D m ≤ X)
    (pi : ℕ → ℝ) (err : ℕ → ℕ → ℝ)
    (bound : ∀ x ∈ ({X,Y} : Finset ℕ), ∀ q r : ℕ, 0<q → r.Coprime q →
      |((primeProgression (m*x+1) q r).card : ℝ)-pi (m*x+1)/q.totient| ≤ err (m*x+1) q) :
    |countRow (primeWindow m X Y) F W D -
      primeMain F W m ((pi (m*Y+1)-pi (m*X+1))/m) D| ≤ primeError F W m X Y err D := by
  have mp := ap m hm
  by_cases active : DisjointModuli F D ∧ D m=1
  · obtain ⟨r,hr⟩ := class_of_disjoint F W D dp
      (fun a ha => slope_unit cw ha (ap a ha) (cop a ha)) cop active.1
    let Q := Modulus F W D
    have qp : 0<Q := Nat.mul_pos wp (prod_pos dp)
    have row : Row F W D r := (hr r).mpr Nat.ModEq.rfl
    have reducedResidue := reduced cw cop row hm active.2
    have inc : m.primeFactors ⊆ Q.primeFactors := by
      intro p hp
      obtain ⟨prime,dv,_⟩ := Nat.mem_primeFactors.mp hp
      exact Nat.mem_primeFactors.mpr ⟨prime,(cw m hm p prime (Nat.le_of_dvd mp dv)).trans
        (dvd_mul_right W _),qp.ne'⟩
    have phi := totient_scale m Q mp.ne' qp.ne' inc
    have hlo := bound X (by simp) (m*Q) (m*r+1) (Nat.mul_pos mp qp) reducedResidue
    have hhi := bound Y (by simp) (m*Q) (m*r+1) (Nat.mul_pos mp qp) reducedResidue
    have setEq : (primeWindow m X Y).filter (Row F W D) =
        (Ioc X Y).filter fun n => n ≡ r [MOD Q] ∧ (m*n+1).Prime := by
      ext n; simp [primeWindow,Q,hr]; tauto
    have inj : Function.Injective (fun n : ℕ => m*n+1) := fun _ _ h =>
      Nat.eq_of_mul_eq_mul_left mp (Nat.add_right_cancel h)
    have count := congrArg card (image_affine_primes m 1 X Y Q r mp)
    rw [card_image_of_injective _ inj,←setEq] at count
    have part := partition (m*X+1) (m*Y+1) (m*Q) (m*r+1) (by gcongr)
    rw [←count] at part
    have realPart := congrArg (fun z : ℕ => (z : ℝ)) part
    push_cast at realPart
    simp only [countRow,primeMain,primeError,if_pos active]
    change |(_ : ℝ) - ((pi (m*Y+1)-pi (m*X+1))/m)/Q.totient| ≤ _
    rw [div_div,←Nat.cast_mul,←phi,sub_div]
    rw [abs_le] at hlo hhi ⊢
    constructor <;> linarith
  · have no : (primeWindow m X Y).filter (Row F W D) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro t ht
      obtain ⟨hit,row⟩ := mem_filter.mp ht
      exact active (row_eligible cw cop hm mp cut hit row)
    simp [countRow,primeMain,primeError,active,no]

/-- Second-moment reduction for *arbitrary signed* finitely supported
coefficients. Only prime discrepancies in reduced classes appear. -/
theorem prime_moment {ι : Type*} (F : Finset ℕ) (W X Y m : ℕ) (L : Finset ι)
    (d : ι → ℕ → ℕ) (w : ι → ℝ)
    (cw : Covered F W) (wp : 0<W) (xy : X≤Y) (hm : m ∈ F) (ap : ∀ a ∈ F, 0<a)
    (dp : ∀ i ∈ L, ∀ a ∈ F, 0<d i a) (cop : ∀ i ∈ L, ∀ a ∈ F, (d i a).Coprime W)
    (cut : ∀ i ∈ L, ∀ j ∈ L, blocks (d i) (d j) m ≤ X)
    (pi : ℕ → ℝ) (err : ℕ → ℕ → ℝ)
    (bound : ∀ x ∈ ({X,Y} : Finset ℕ), ∀ q r : ℕ, 0<q → r.Coprime q →
      |((primeProgression (m*x+1) q r).card : ℝ)-pi (m*x+1)/q.totient| ≤ err (m*x+1) q) :
    |moment (primeWindow m X Y) F W L d w -
      quadratic L d w (primeMain F W m ((pi (m*Y+1)-pi (m*X+1))/m))| ≤
      quadratic L d (fun i => |w i|) (primeError F W m X Y err) := by
  rw [expand]
  apply compare
  intro i hi j hj
  exact prime_row_error cw wp xy hm ap
    (fun a ha => Nat.pos_of_ne_zero (Nat.lcm_ne_zero (dp i hi a ha).ne' (dp j hj a ha).ne'))
    (fun a ha => ((cop i hi a ha).mul_left (cop j hj a ha)).of_dvd_left
      (Nat.lcm_dvd (dvd_mul_right ..) (dvd_mul_left ..))) (cut i hi j hj) pi err bound

#print axioms prime_moment
end EgyptianWindow.AffineCRT

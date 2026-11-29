import SparseHeights

open Finset
namespace EgyptianWindow

/-- A restricted consequence of Ford, Sieve Methods, Theorem 7.6 (m=2).
The slopes are fixed, distinct and positive, and the intercepts are
nonnegative and at most J*Y for a fixed J. -/
def AffineSieve : Prop :=
  ∃ k : ℕ, ∀ F : Finset ℕ, F.card = k → (∀ a ∈ F, 0 < a) →
    ∀ J : ℕ, ∃ Y₀ : ℕ, ∀ Y ≥ Y₀, ∀ b : ℕ → ℕ,
      (∀ a ∈ F, b a ≤ J*Y) →
      (∀ p : ℕ, p.Prime → ∃ r : ℕ, ∀ a ∈ F, ¬p ∣ a*r+b a) →
      (∀ a ∈ F, ∀ c ∈ F, a < c → a*b c ≠ c*b a) →
      ∃ n, Y < n ∧ n ≤ 2*Y ∧ ∃ a ∈ F, ∃ c ∈ F,
        a < c ∧ (a*n+b a).Prime ∧ (c*n+b c).Prime

theorem shortPrimes_of_affineSieve (sieve : AffineSieve) : ShortPrimes := by
  obtain ⟨k,hs⟩ := sieve
  refine ⟨k,fun F hF pos => ?_⟩
  let U := F.sup id
  have top (a : ℕ) (ha : a ∈ F) : a ≤ U := le_sup (f := id) ha
  obtain ⟨Y₀,hY⟩ := hs F hF pos (16*U+1)
  refine ⟨8*(Y₀+1),fun X hX => ?_⟩
  let Y := X/8
  let Z := X-Y
  have y₀ : Y₀+1 ≤ Y := by dsimp [Y]; omega
  have z : Z+Y=X := by dsimp [Z,Y]; omega
  have near : Z ≤ 16*Y := by dsimp [Y,Z]; omega
  let b (a : ℕ) := a*Z+1
  have cap (a : ℕ) (ha : a ∈ F) : b a ≤ (16*U+1)*Y := by
    have h := Nat.mul_le_mul (top a ha) near
    dsimp [b]; nlinarith only [h,y₀,Nat.zero_le Y₀]
  have admiss (p : ℕ) (hp : p.Prime) : ∃ r : ℕ, ∀ a ∈ F, ¬p ∣ a*r+b a := by
    let r := (p-1)*Z
    refine ⟨r,fun a _ => ?_⟩
    have h : r+Z=p*Z := by dsimp [r]; rw [←Nat.succ_mul]; congr 1; have := hp.pos; omega
    have idn : a*r+b a=p*(a*Z)+1 := by dsimp [b]; calc
      _ = a*(r+Z)+1 := by ring
      _ = _ := by rw [h]; ring
    rw [idn,← Nat.dvd_add_iff_right (dvd_mul_right p (a*Z))]
    exact hp.not_dvd_one
  have indep (a : ℕ) (_ : a ∈ F) (c : ℕ) (_ : c ∈ F) (lt : a<c) :
      a*b c ≠ c*b a := by dsimp [b]; nlinarith
  obtain ⟨n,lo,up,a,ha,c,hc,lt,pa,pc⟩ := hY Y (by omega) b cap admiss indep
  have span : 8*Y ≤ X := by dsimp [Y]; omega
  refine ⟨n+Z,by omega,by omega,a,ha,c,hc,lt,?_,?_⟩
  · convert pa using 1; dsimp [b]; ring
  · convert pc using 1; dsimp [b]; ring

#print axioms shortPrimes_of_affineSieve
end EgyptianWindow

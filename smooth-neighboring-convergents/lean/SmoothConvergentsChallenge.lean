module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.ModEq
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.NumberTheory.DiophantineApproximation.Basic
public import Mathlib.NumberTheory.Multiplicity
public import Mathlib.Tactic.Group
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Topology.Algebra.Group.SubmonoidClosure
public import Mathlib.Topology.Baire.CompleteMetrizable
public import Mathlib.Topology.Baire.Lemmas
public import Mathlib.Topology.Instances.AddCircle.DenseSubgroup
public import Mathlib.Topology.Instances.Irrational

@[expose] public section
noncomputable section
namespace SmoothConvergents
open Real Filter Set
open scoped Topology

def Signed (q x y : ℕ) : Prop :=
  (x : ZMod q) = y ∨ (x : ZMod q) = -y

def factor (p x y : ℕ) :=
  p ^ (multiplicity p (x^(p-1)+y^(p-1)) + multiplicity p (x^(p-1)-y^(p-1)))

/-- For bases coprime to `q`, this is membership in the kernel of the homomorphism
`(a, b) ↦ R^a * S^b` from ℤ² to the units modulo `q`, where `R` and `S` are the
unique units represented by `r` and `s`. Doubling a signed solution gives residue +1. -/
def Rel (q r s : ℕ) (a b : ℤ) :=
  ∀ R S : (ZMod q)ˣ, (R:ZMod q) = r → (S:ZMod q) = s → R^a*S^b = 1

def Primes (p r s : ℕ) :=
  p.Prime ∧ r.Prime ∧ s.Prime ∧ p ≠ r ∧ p ≠ s ∧ r ≠ s

def smooth (r s u w : ℕ) := r^u*s^w

def Lower (q r s : ℕ) (c : ℝ) := ∀ u w i j : ℕ,
  q < smooth r s u w → smooth r s u w < 2*q →
  Signed q (smooth r s u w * smooth r s i j) 1 → c*√(q:ℝ) ≤ log (smooth r s i j)

def Upper (q r s : ℕ) (l h C : ℝ) :=
  ∃ u w i j : ℕ, l*q < smooth r s u w ∧ (smooth r s u w : ℝ) < h*q ∧
    q < smooth r s i j ∧ Signed q (smooth r s u w * smooth r s i j) 1 ∧
    log (smooth r s i j) ≤ C*√(q:ℝ)

def Transition (x : ℝ) (P q Q : ℕ) :=
  ∃ n : ℕ, x.convergent n = (P:ℚ)/q ∧ (x.convergent n).den = q ∧
    (x.convergent (n+1)).den = Q

def TwoPrimes (p r s : ℕ) (c C : ℝ) (v P Q : ℕ) :=
  p^v < P ∧ P < 2*p^v ∧ p^v < Q ∧
  (∃ u w i j : ℕ, P = smooth r s u w ∧ Q = smooth r s i j) ∧
  c*√((p:ℝ)^v) ≤ log Q ∧ log Q ≤ C*√((p:ℝ)^v)

def rate (p r : ℕ) := log r / (4*factor p r 1)

def OnePrime (p r : ℕ) (v P Q : ℕ) :=
  p^v < P ∧ P < 2*p^v ∧ p^v < Q ∧
  (∃ u j : ℕ, P = r^u ∧ Q = r^j) ∧
  rate p r * (p:ℝ)^v ≤ log Q ∧ log Q ≤ log r * (p:ℝ)^v

def Supported (F : Finset ℕ) (n : ℕ) := ∀ r : ℕ, r.Prime → r ∣ n → r ∈ F

def Eligible (F : Finset ℕ) (q n : ℕ) := 1 < n ∧ Supported F n ∧ Signed q n 1

def Minimum (F : Finset ℕ) (q n : ℕ) :=
  Eligible F q n ∧ ∀ m, Eligible F q m → n ≤ m

def Realizes (F : Finset ℕ) (q n : ℕ) (l h : ℝ) :=
  ∃ P Q : ℕ, Supported F P ∧ Supported F Q ∧
    l*q < P ∧ (P:ℝ) < h*q ∧ q < Q ∧ Signed q (P*Q) 1 ∧ Q ≤ n

def SystemOfPrimes (p : ℕ) (F : Finset ℕ) :=
  p.Prime ∧ 1 < F.card ∧ ∀ r ∈ F, Nat.Prime r ∧ p ≠ r

def Minima (p : ℕ) (F : Finset ℕ) (N : ℕ → ℕ) :=
  ∀ v, Minimum F (p^v) (N v)

def Rich (F : Finset ℕ) (n D : ℕ) :=
  ∃ r ∈ F, ∃ s ∈ F, r ≠ s ∧ ∃ a : ℕ, r^a ∣ n ∧ n ≤ (r^a)^F.card ∧ s^D ∣ n

def Exponent (p : ℕ) (N : ℕ → ℕ) (α : ℝ) :=
  (∀ b < α, ∀ᶠ v : ℕ in atTop, b*(v*log p) < log (log (N v))) ∧
  (∀ b > α, ∃ᶠ v : ℕ in atTop, log (log (N v)) < b*(v*log p))

def NearLevels (p : ℕ) (F : Finset ℕ) (N : ℕ → ℕ) (α : ℝ) (f : ℕ → ℕ) :=
  StrictMono f ∧ (∀ i, Rich F (N (f i)) i) ∧
  Tendsto (fun i ↦ log (log (N (f i))) / (f i * log p)) atTop (𝓝 α)

def Exact (F : Finset ℕ) (q n : ℕ) (l h : ℝ) :=
  ∃ P Q : ℕ, Supported F P ∧ Supported F Q ∧ l*q < P ∧ (P:ℝ) < h*q ∧
    q < Q ∧ Signed q (P*Q) 1 ∧ P*Q = n

def Attained (F : Finset ℕ) (p : ℕ) (N f : ℕ → ℕ) (v P Q : ℕ) :=
  v ∈ Set.range f ∧ Supported F P ∧ Supported F Q ∧
    p^v < P ∧ P < 2*p^v ∧ p^v < Q ∧ P*Q = N v

theorem patch (P q Q : ℕ) (hq : 0 < q) (hl : q < Q) (h : Signed q (P*Q) 1) :
    ∃ x : ℝ, ∀ᶠ y in 𝓝 x, Transition y P q Q ∧ |y-P/q| < 1/((q:ℝ)*Q) := by
  sorry

theorem unit_bound (p x y : ℕ) (hp : p.Prime) (hy : y < x)
    (hx : ¬ p ∣ x) (hy' : ¬ p ∣ y) (m v : ℕ) (hm : 0 < m)
    (hs : Signed (p^v) (x^m) (y^m)) : p^v ≤ factor p x y * (2*m) := by
  sorry

theorem numerator (r s : ℕ) (hr : r.Prime) (hs : s.Prime) (hn : r ≠ s)
    (l h : ℝ) (hl : 0 < l) (hlt : l < h) :
    ∃ M : ℕ, ∀ᶠ y : ℝ in atTop, ∃ u w : ℕ, w ≤ M ∧
      l*y < smooth r s u w ∧ (smooth r s u w:ℝ) < h*y := by
  sorry

/-- Two independent short vectors in the residue-one lattice give a covering of ℤ².
Coprimality ensures that both bases represent units, so integer powers are defined. -/
theorem covering (q r s t : ℕ) (hr : r.Coprime q) (hs : s.Coprime q)
    (a b c d : ℤ) (h : Rel q r s a b) (k : Rel q r s c d)
    (hn : a*d ≠ b*c) (ha : a.natAbs ≤ t) (hb : b.natAbs ≤ t)
    (hc : c.natAbs ≤ t) (hd : d.natAbs ≤ t) (x y : ℤ) :
    ∃ i j : ℤ, Rel q r s i j ∧ (x-i).natAbs ≤ 2*t ∧ (y-j).natAbs ≤ 2*t := by
  sorry

theorem balanced (p r s : ℕ) (hp : Primes p r s) :
    ∃ C : ℕ, 0 < C ∧ ∀ N : ℕ, ∃ v ≥ N,
      (∀ A B : ℕ, A+B ≠ 0 → Signed (p^v) (r^A*s^B) 1 → p^v ≤ (C*(A+B))^2*p) ∧
      (∀ u w : ℕ, ∃ i j : ℕ, (p^(v+1)).sqrt ≤ i ∧ i ≤ 5*(p^(v+1)).sqrt ∧
        (p^(v+1)).sqrt ≤ j ∧ j ≤ 5*(p^(v+1)).sqrt ∧ r^(u+i)*s^(w+j) ≡ 1 [MOD p^v]) := by
  sorry

theorem linear_lower (p r : ℕ) (hp : p.Prime) (hr : r.Prime) (hn : p ≠ r) :
    ∀ᶠ v : ℕ in atTop, ∀ u j : ℕ, p^v < r^u → r^u < 2*p^v →
      Signed (p^v) (r^u*r^j) 1 → rate p r * (p:ℝ)^v ≤ log ((r:ℝ)^j) := by
  sorry

theorem one_prime (p r : ℕ) (hp : p.Prime) (hr : r.Prime) (hn : p ≠ r) :
    ∃ G : Set ℝ, Dense G ∧ IsGδ G ∧ ∀ x ∈ G, Irrational x ∧
      (x ∈ Ioo (1:ℝ) 2 → ∀ N : ℕ, ∃ v ≥ N, ∃ P Q : ℕ,
        OnePrime p r v P Q ∧ Transition x P (p^v) Q) := by
  sorry

theorem scales (p r s : ℕ) (hp : Primes p r s) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ V : Set ℕ, V.Infinite ∧
      (∀ v ∈ V, Lower (p^v) r s c) ∧
      ∀ l h : ℝ, 1 ≤ l → l < h → h ≤ 2 →
        ∀ᶠ v : ℕ in atTop, v ∈ V → Upper (p^v) r s l h C := by
  sorry

theorem two_primes (p r s : ℕ) (hp : Primes p r s) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ G : Set ℝ, Dense G ∧ IsGδ G ∧
      ∀ x ∈ G, Irrational x ∧ (x ∈ Ioo (1:ℝ) 2 →
        ∀ N : ℕ, ∃ v ≥ N, ∃ P Q : ℕ, TwoPrimes p r s c C v P Q ∧ Transition x P (p^v) Q) := by
  sorry

theorem has_minimum (p : ℕ) (F : Finset ℕ) (hp : SystemOfPrimes p F) (v : ℕ) :
    ∃ n, Minimum F (p^v) n := by
  sorry

theorem transfer (F : Finset ℕ) (p : ℕ) (hp : SystemOfPrimes p F)
    (l h : ℝ) (hl : 1 ≤ l) (hlt : l < h) (hh : h ≤ 2) :
    ∃ K : ℕ, 0 < K ∧ ∀ᶠ v : ℕ in atTop, ∀ n, Minimum F (p^v) n →
      Realizes F (p^v) (n^K) l h ∧
      ∀ P Q : ℕ, Supported F P → Supported F Q → p^v < P → P < 2*p^v →
        p^v < Q → Signed (p^v) (P*Q) 1 → n ≤ Q^3 := by
  sorry

theorem half (p : ℕ) (F : Finset ℕ) (N : ℕ → ℕ) (hp : SystemOfPrimes p F)
    (hm : Minima p F N) (α : ℝ) (he : Exponent p N α) : α ≤ 1/2 := by
  sorry

theorem exact_minimum (p : ℕ) (F : Finset ℕ) (N : ℕ → ℕ) (hp : SystemOfPrimes p F)
    (hm : Minima p F N) (α : ℝ) (hα : 0 < α) (ha : α < 1) (he : Exponent p N α) :
    ∃ f : ℕ → ℕ, NearLevels p F N α f ∧
      (∀ l h : ℝ, 1 ≤ l → l < h → h ≤ 2 →
        ∀ᶠ i : ℕ in atTop, Exact F (p^f i) (N (f i)) l h) ∧
      ∃ G : Set ℝ, Dense G ∧ IsGδ G ∧ ∀ x ∈ G, Irrational x ∧
        (x ∈ Ioo (1:ℝ) 2 → ∀ m : ℕ, ∃ v ≥ m, ∃ P Q : ℕ,
          Attained F p N f v P Q ∧ Transition x P (p^v) Q) := by
  sorry

theorem endpoint (F : Finset ℕ) (q n : ℕ → ℕ) (hq : ∀ i, 0 < q i)
    (hm : ∀ i, Minimum F (q i) (n i))
    (hs : ∀ l h : ℝ, 1 ≤ l → l < h → h ≤ 2 →
      ∀ᶠ i : ℕ in atTop, Exact F (q i) (n i) l h)
    (l h : ℝ) (hl : 1 ≤ l) (hlt : l < h) (hh : h ≤ 2) (δ : ℝ) (hd : 0 < δ) :
    ∀ᶠ i : ℕ in atTop,
      (∀ P Q : ℕ, Supported F P → Supported F Q → q i < P →
        (P:ℝ) < h*q i → q i < Q → Signed (q i) (P*Q) 1 →
        log (n i) - log (h*q i) ≤ log Q) ∧
      (∃ P Q : ℕ, Supported F P ∧ Supported F Q ∧ l*q i < P ∧ (P:ℝ) < h*q i ∧
        q i < Q ∧ P*Q = n i ∧ log Q < log (n i) - log (h*q i) + δ) := by
  sorry

end SmoothConvergents

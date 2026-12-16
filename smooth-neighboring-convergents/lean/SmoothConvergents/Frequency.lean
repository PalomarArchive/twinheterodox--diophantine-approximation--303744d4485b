module

public import SmoothConvergents.PrimeGap

@[expose] public section
noncomputable section
namespace SmoothConvergents
open Finset Real


/-- Membership in the signed lattice for prime power modulus q. -/
def Lattice (q r s : ℕ) (a b : ℤ) :=
  ∀ R S : (ZMod q)ˣ, (R:ZMod q) = r → (S:ZMod q) = s →
    (↑(R^a*S^b) : ZMod q) = 1 ∨ (↑(R^a*S^b) : ZMod q) = -1

/-- Minimize squared Euclidean length, allowing all ties. -/
def Shortest (q r s : ℕ) (a b : ℤ) :=
  (a ≠ 0 ∨ b ≠ 0) ∧ Lattice q r s a b ∧ ∀ c d : ℤ, (c ≠ 0 ∨ d ≠ 0) →
    Lattice q r s c d → a.natAbs^2 + b.natAbs^2 ≤ c.natAbs^2 + d.natAbs^2

theorem Rel.lattice {q r s : ℕ} {a b : ℤ} (h : Rel q r s a b) : Lattice q r s a b :=
  fun R S x y => Or.inl (by rw [h R S x y, Units.val_one])

theorem shortest_exists (p r s : ℕ) (hp : Primes p r s) (v : ℕ) :
    ∃ a b : ℤ, Shortest (p^v) r s a b := by
  classical
  let P (n : ℕ) := ∃ a b : ℤ, (a ≠ 0 ∨ b ≠ 0) ∧ Lattice (p^v) r s a b ∧
    a.natAbs^2 + b.natAbs^2 = n
  obtain ⟨c,d,hc,_,_,hd⟩ := short (p^v) r s (pow_pos hp.1.pos _)
  have hn : ∃ n, P n := ⟨_,c,d,hc,hd.lattice,rfl⟩
  obtain ⟨a,b,ha,hb,he⟩ := Nat.find_spec hn
  refine ⟨a,b,ha,hb,?_⟩
  intro x y hxy hh
  rw [he]
  exact Nat.find_min' hn ⟨x,y,hxy,hh,rfl⟩

theorem Shortest.short {p r s v : ℕ} {a b : ℤ} (h : Shortest (p^v) r s a b) (hp : p.Prime) :
    SignedShort p r s v a b := by
  obtain ⟨c,d,hc,hx,hy,hd⟩ := SmoothConvergents.short (p^v) r s (pow_pos hp.pos _)
  have he := h.2.2 c d hc hd.lattice
  have ha := Nat.pow_le_pow_left hx 2
  have hb := Nat.pow_le_pow_left hy 2
  refine ⟨h.1,?_,?_,?_⟩
  · nlinarith
  · nlinarith
  intro R S hr hs
  rw [mul_comm 2 a,mul_comm 2 b,zpow_mul,zpow_mul,← mul_zpow]
  apply Units.ext
  rw [show (2:ℤ) = ((2:ℕ):ℤ) from rfl,zpow_natCast,Units.val_pow_eq_pow_val,Units.val_one]
  rcases h.2.1 R S hr hs with hl|hl <;> rw [hl] <;> norm_num

theorem effective_gap (p : ℕ) (F : Finset ℕ) (hp : p.Prime)
    (hf : ∀ t ∈ F, Nat.Prime t ∧ p ≠ t) :
    0 < Fixed.gapCost p F ∧ PowerGap p F (Fixed.gapCost p F) :=
  ⟨Fixed.gapCost_pos hp F,Fixed.power_gap hp hf⟩

theorem exponent_bounds (p : ℕ) (F : Finset ℕ) (hp : SystemOfPrimes p F)
    (N : ℕ → ℕ) (α : ℝ) (hm : Minima p F N) (he : Exponent p N α) :
    0 < α ∧ 1 / (2*Fixed.gapCost p F:ℝ) ≤ α ∧ α ≤ 1/2 := by
  obtain ⟨hk,hg⟩ := effective_gap p F hp.1 hp.2.2
  have hb := positive_of_gap hp.1 hm he hk hg
  refine ⟨lt_of_lt_of_le (by positivity) hb,hb,?_⟩
  exact half p F N hp hm α he

theorem frequency (p r s : ℕ) (hp : Primes p r s) (a b : ℕ → ℤ)
    (hs : ∀ v, Shortest (p^v) r s (a v) (b v)) (v : ℕ)
    (hv : overhead p r s + 1 ≤ v) :
    ∃ w ≥ v, w+1 ≤ (4*Fixed.gapCost p {r,s}+5)*v ∧ a w*b (w+1) ≠ b w*a (w+1) := by
  have hf : ∀ t ∈ ({r,s}:Finset ℕ), Nat.Prime t ∧ p ≠ t := by
    simp only [Finset.mem_insert,Finset.mem_singleton]
    rintro t (rfl|rfl)
    · exact ⟨hp.2.1,hp.2.2.2.1⟩
    · exact ⟨hp.2.2.1,hp.2.2.2.2.1⟩
  exact frequency_of_gap hp (Fixed.power_gap hp.1 hf) a b (fun i => (hs i).short hp.1) v hv

end SmoothConvergents

module

public import Mathlib.NumberTheory.Multiplicity
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Data.Nat.ModEq

@[expose] public section
noncomputable section
namespace SmoothConvergents
open Finset


def Signed (q x y : ℕ) : Prop :=
  (x : ZMod q) = y ∨ (x : ZMod q) = -y

theorem Signed.square {q x y : ℕ} (h : Signed q x y) :
    x^2 ≡ y^2 [MOD q] := by
  rw [← ZMod.natCast_eq_natCast_iff]
  push_cast
  rcases h with h|h <;> simp [h]

theorem Signed.pow {q x y : ℕ} (h : Signed q x y) (n : ℕ) :
    Signed q (x^n) (y^n) := by
  unfold Signed
  push_cast
  rcases h with h|h
  · exact Or.inl (congrArg (·^n) h)
  rcases Nat.even_or_odd n with he|ho
  · exact Or.inl (by rw [h,he.neg_pow])
  exact Or.inr (by rw [h,ho.neg_pow])

def factor (p x y : ℕ) :=
  p ^ (multiplicity p (x^(p-1)+y^(p-1)) + multiplicity p (x^(p-1)-y^(p-1)))

theorem unit_dvd (p x y : ℕ) (hp : p.Prime) (hy : y < x)
    (hx : ¬ p ∣ x) (hy' : ¬ p ∣ y) (m v : ℕ) (hm : 0 < m)
    (hs : Signed (p^v) (x^m) (y^m)) : p^v ∣ factor p x y * (2*m) := by
  let _ : Fact p.Prime := ⟨hp⟩
  let X := x^(p-1)
  let Y := y^(p-1)
  have hX : ¬p ∣ X := fun h ↦ hx (hp.dvd_of_dvd_pow h)
  have hl : Y < X := Nat.pow_lt_pow_left hy (by have := hp.two_le;omega)
  have red (z : ℕ) (hz : ¬p ∣ z) : (z : ZMod p)^(p-1) = 1 :=
    ZMod.pow_card_sub_one_eq_one (by rwa [Ne, ZMod.natCast_eq_zero_iff])
  have hxy : p ∣ X - Y := by
    rw [← Nat.modEq_iff_dvd' hl.le,← ZMod.natCast_eq_natCast_iff]
    unfold X Y
    rw [Nat.cast_pow,Nat.cast_pow,red x hx,red y hy']
  have h0 : 2*m ≠ 0 := by omega
  have hl' := Nat.pow_lt_pow_left hl h0
  have hd : p^v ∣ X^(2*m)-Y^(2*m) := by
    rw [← Nat.modEq_iff_dvd' hl'.le]
    have h := hs.square.symm.pow (p-1)
    simp only [← pow_mul] at h
    unfold X Y
    rw [← pow_mul,← pow_mul,show (p-1)*(2*m) = m*2*(p-1) by ring]
    exact h
  have hv := (Nat.finiteMultiplicity_iff.mpr
    ⟨hp.ne_one,Nat.sub_pos_of_lt hl'⟩).le_multiplicity_of_pow_dvd hd
  have hh : v ≤ multiplicity p (X+Y) + multiplicity p (X-Y) + multiplicity p (2*m) := by
    rcases hp.eq_two_or_odd with h|h
    · subst p
      have := Nat.multiplicity_pow_two_sub_pow hl hxy hX h0 (even_two_mul m)
      omega
    · rw [Nat.multiplicity_pow_sub_pow (Nat.odd_iff.mpr h) hl hxy hX h0] at hv
      omega
  apply (pow_dvd_pow p hh).trans
  rw [pow_add]
  exact Nat.mul_dvd_mul_left _ (pow_multiplicity_dvd _ _)

theorem unit_bound (p x y : ℕ) (hp : p.Prime) (hy : y < x)
    (hx : ¬ p ∣ x) (hy' : ¬ p ∣ y) (m v : ℕ) (hm : 0 < m)
    (hs : Signed (p^v) (x^m) (y^m)) : p^v ≤ factor p x y * (2*m) := by
  exact Nat.le_of_dvd (by have := hp.pos; unfold factor; positivity)
    (unit_dvd p x y hp hy hx hy' m v hm hs)

end SmoothConvergents

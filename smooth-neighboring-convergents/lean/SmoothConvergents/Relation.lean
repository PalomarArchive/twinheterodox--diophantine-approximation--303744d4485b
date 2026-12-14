module

public import SmoothConvergents.Units
public import Mathlib.Tactic.Group

@[expose] public section
noncomputable section
namespace SmoothConvergents
open Finset


/-- For bases coprime to `q`, this is membership in the kernel of the homomorphism
`(a, b) ↦ R^a * S^b` from ℤ² to the units modulo `q`, where `R` and `S` are the
unique units represented by `r` and `s`. Doubling a signed solution gives residue +1. -/
def Rel (q r s : ℕ) (a b : ℤ) :=
  ∀ R S : (ZMod q)ˣ, (R:ZMod q) = r → (S:ZMod q) = s → R^a*S^b = 1

variable {q r s : ℕ} {a b c d : ℤ}

/-- At coprime bases it suffices to test the two canonical units. -/
theorem rel_iff_unit_pow (hr : r.Coprime q) (hs : s.Coprime q) :
    Rel q r s a b ↔ (ZMod.unitOfCoprime r hr)^a * (ZMod.unitOfCoprime s hs)^b = 1 := by
  constructor
  · intro h
    exact h _ _ (ZMod.coe_unitOfCoprime r hr) (ZMod.coe_unitOfCoprime s hs)
  · intro h R S hR hS
    have er : R = ZMod.unitOfCoprime r hr :=
      Units.ext (hR.trans (ZMod.coe_unitOfCoprime r hr).symm)
    have es : S = ZMod.unitOfCoprime s hs :=
      Units.ext (hS.trans (ZMod.coe_unitOfCoprime s hs).symm)
    rwa [er, es]

theorem combine_units {R S : (ZMod q)ˣ} (h : R^a*S^b = 1) (k : R^c*S^d = 1)
    (i j : ℤ) : R^(a*i+c*j)*S^(b*i+d*j) = 1 := by
  rw [zpow_add,zpow_add,zpow_mul,zpow_mul,zpow_mul,zpow_mul,mul_mul_mul_comm,
    ← mul_zpow,← mul_zpow,h,k,one_zpow,one_zpow,mul_one]

theorem Rel.combine (h : Rel q r s a b) (k : Rel q r s c d) (i j : ℤ) :
    Rel q r s (a*i+c*j) (b*i+d*j) := by
  intro R S hr hs
  exact combine_units (h R S hr hs) (k R S hr hs) i j

theorem Rel.scale (h : Rel q r s a b) (i : ℤ) :
    Rel q r s (a*i) (b*i) := by simpa using h.combine h i 0

theorem of_diff {i j k l : ℕ} (he : r^i*s^j ≡ r^k*s^l [MOD q]) :
    Rel q r s ((i:ℤ)-k) ((j:ℤ)-l) := by
  intro R S hr hs
  have hh : R^i*S^j = R^k*S^l := by
    apply Units.ext
    rw [← ZMod.natCast_eq_natCast_iff] at he
    simpa only [Units.val_mul,Units.val_pow_eq_pow_val,hr,hs,Nat.cast_mul,Nat.cast_pow] using he
  rw [zpow_sub,zpow_sub,zpow_natCast,zpow_natCast,zpow_natCast,zpow_natCast,
    mul_mul_mul_comm,hh,← mul_inv, mul_inv_cancel]

theorem to_diff (hr : r.Coprime q) (hs : s.Coprime q) {i j k l : ℕ}
    (h : Rel q r s ((i:ℤ)-k) ((j:ℤ)-l)) :
    r^i*s^j ≡ r^k*s^l [MOD q] := by
  have he := (rel_iff_unit_pow hr hs).mp h
  rw [zpow_sub,zpow_sub,zpow_natCast,zpow_natCast,zpow_natCast,zpow_natCast,
    mul_mul_mul_comm,← mul_inv, mul_inv_eq_one] at he
  rw [← ZMod.natCast_eq_natCast_iff]
  simpa using congrArg Units.val he

theorem Rel.reduce (h : Rel q r s a b) (hr : r.Coprime q) (hs : s.Coprime q)
    {p : ℕ} (hd : p ∣ q) : Rel p r s a b := by
  rw [← Int.toNat_sub_toNat_neg a,← Int.toNat_sub_toNat_neg b] at h ⊢
  exact of_diff ((to_diff hr hs h).of_dvd hd)

theorem short (q r s : ℕ) (hq : 0 < q) :
    ∃ a b : ℤ, (a ≠ 0 ∨ b ≠ 0) ∧ a.natAbs ≤ q.sqrt ∧ b.natAbs ≤ q.sqrt ∧ Rel q r s a b := by
  let _ : NeZero q := ⟨hq.ne'⟩
  let f := fun x : Fin (q.sqrt+1) × Fin (q.sqrt+1) ↦ (r^x.1.val*s^x.2.val : ZMod q)
  obtain ⟨⟨i,j⟩,⟨k,l⟩,hne,he⟩ := Fintype.exists_ne_map_eq_of_card_lt f
    (by rw [ZMod.card,Fintype.card_prod,Fintype.card_fin]; exact Nat.lt_succ_sqrt _)
  refine ⟨(i.val:ℤ)-k.val,(j.val:ℤ)-l.val,?_,by omega,by omega,of_diff ?_⟩
  · by_contra! h
    exact hne (Prod.ext (Fin.ext (by dsimp;omega)) (Fin.ext (by dsimp;omega)))
  · rw [← ZMod.natCast_eq_natCast_iff]
    push_cast
    exact he

end SmoothConvergents

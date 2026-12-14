module

public import SmoothConvergents.Direction

@[expose] public section
noncomputable section
namespace SmoothConvergents
open Finset


theorem round_coord {D a c U V x : ℤ} {t : ℕ}
    (hd : D ≠ 0) (ha : a.natAbs ≤ t) (hc : c.natAbs ≤ t)
    (he : D*x = a*U + c*V) :
    (x-(a*(U/D)+c*(V/D))).natAbs ≤ 2*t := by
  have err (y : ℤ) : (y%D).natAbs ≤ D.natAbs := by
    have h := Int.emod_lt_abs y hd
    rw [← Int.natCast_natAbs] at h
    have := Int.emod_nonneg y hd
    omega
  have hi : D*(x-(a*(U/D)+c*(V/D))) = a*(U%D) + c*(V%D) := by
    linear_combination he - a*Int.emod_add_mul_ediv U D - c*Int.emod_add_mul_ediv V D
  apply le_of_mul_le_mul_left _ (Int.natAbs_pos.mpr hd)
  rw [← Int.natAbs_mul,hi]
  refine (Int.natAbs_add_le _ _).trans ?_
  rw [Int.natAbs_mul,Int.natAbs_mul]
  calc
    _ ≤ t*D.natAbs + t*D.natAbs :=
      Nat.add_le_add (Nat.mul_le_mul ha (err _)) (Nat.mul_le_mul hc (err _))
    _ = _ := by ring

/-- Two independent short vectors in the residue-one lattice give a covering of ℤ².
Coprimality ensures that both bases represent units, so integer powers are defined. -/
theorem covering (q r s t : ℕ) (hr : r.Coprime q) (hs : s.Coprime q)
    (a b c d : ℤ) (h : Rel q r s a b) (k : Rel q r s c d)
    (hn : a*d ≠ b*c) (ha : a.natAbs ≤ t) (hb : b.natAbs ≤ t)
    (hc : c.natAbs ≤ t) (hd : d.natAbs ≤ t) (x y : ℤ) :
    ∃ i j : ℤ, Rel q r s i j ∧ (x-i).natAbs ≤ 2*t ∧ (y-j).natAbs ≤ 2*t := by
  let D := a*d-b*c
  let U := d*x-c*y
  let V := a*y-b*x
  have he : D ≠ 0 := sub_ne_zero.mpr hn
  have h₁ := (rel_iff_unit_pow hr hs).mp h
  have h₂ := (rel_iff_unit_pow hr hs).mp k
  exact ⟨_,_,(rel_iff_unit_pow hr hs).mpr (combine_units h₁ h₂ (U/D) (V/D)),
    round_coord he ha hc (by unfold D U V;ring),round_coord he hb hd (by unfold D U V;ring)⟩

theorem box (q r s t : ℕ) (a b c d : ℤ) (h : Rel q r s a b) (k : Rel q r s c d)
    (hn : a*d ≠ b*c) (ha : a.natAbs ≤ t) (hb : b.natAbs ≤ t)
    (hc : c.natAbs ≤ t) (hd : d.natAbs ≤ t) (hr : r.Coprime q) (hs : s.Coprime q)
    (u w : ℕ) :
    ∃ i j : ℕ, t ≤ i ∧ i ≤ 5*t ∧ t ≤ j ∧ j ≤ 5*t ∧
      r^(u+i)*s^(w+j) ≡ 1 [MOD q] := by
  obtain ⟨x,y,hxy,hx,hy⟩ := covering q r s t hr hs a b c d h k hn ha hb hc hd
    (u+3*(t:ℤ)) (w+3*(t:ℤ))
  refine ⟨x.toNat-u,y.toNat-w,by omega,by omega,by omega,by omega,?_⟩
  have h' : Rel q r s ((↑(u+(x.toNat-u)):ℤ)-↑(0:ℕ)) ((↑(w+(y.toNat-w)):ℤ)-↑(0:ℕ)) := by
    convert hxy using 1 <;> omega
  simpa using to_diff hr hs h'

end SmoothConvergents

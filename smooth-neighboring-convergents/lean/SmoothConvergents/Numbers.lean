module

public import SmoothConvergents.Grid

@[expose] public section
noncomputable section
namespace SmoothConvergents.Fixed
open Finset Polynomial


/-- The construction uses d independent variables after eliminating one logarithm.
All constants except W are independent of the height of the two integers. -/
def bitBase (d B : ℕ) := 100*(12+3*d+(d+1)*B) + (4+3*(d+1))*(d+2)
def rounds (d B : ℕ) := 2 ^ bitBase d B
def width (d H : ℕ) := 2*H^3*(2*H^2)^(d+1)

variable {H d B L W : ℕ}

theorem sq_le_pow (Y : ℕ) (hY : 4 ≤ Y) : Y^2 ≤ 2^Y := by
  induction Y, hY using Nat.le_induction with
  | base => decide
  | succ i hi ih =>
    rw [pow_succ 2 i]
    nlinarith

theorem rounds_large (d B : ℕ) :
    100*(12+3*d+(d+1)*B) ≤ rounds d B :=
  (Nat.le_add_right ..).trans Nat.lt_two_pow_self.le

theorem rounds_length (d B : ℕ) (hH : H = rounds d B) (hL : L = width d H) :
    L^(d+1)*L ≤ 2^H := by
  let Y := bitBase d B
  have hy : 4 ≤ Y := by unfold Y bitBase;omega
  have hx : (4+3*(d+1))*(d+2) ≤ Y := by unfold Y bitBase;omega
  have he : L = 2^(1+Y*3+(1+Y*2)*(d+1)) := by
    rw [hL,width,hH]
    change 2*(2^Y)^3*(2*(2^Y)^2)^(d+1) = _
    rw [pow_add 2 (1+Y*3),pow_add 2 1,pow_one,pow_mul 2 Y,pow_mul 2 (1+Y*2),
      pow_add 2 1,pow_one,pow_mul 2 Y]
  rw [← pow_succ,he,← pow_mul,hH]
  apply Nat.pow_le_pow_right (by decide)
  refine le_trans ?_ (sq_le_pow Y hy)
  have h1 : 1+Y*3+(1+Y*2)*(d+1) ≤ Y*(4+3*(d+1)) := by
    nlinarith only [hy,Nat.mul_le_mul_right (d+1) (show 1 ≤ Y by omega)]
  rw [sq]
  exact (Nat.mul_le_mul_right (d+2) h1).trans (by rw [mul_assoc];exact Nat.mul_le_mul_left Y hx)

theorem enough_rows (hH : 1 ≤ H) (hL : L = width d H) (W : ℕ) :
    2*(H^3*W*(H*(H*L)+1)^(d+1)) ≤ L^(d+1)*(L*W) := by
  have h0 : 0 < L := by rw [hL,width];positivity
  have h1 : H*(H*L)+1 ≤ 2*H^2*L := by
    have : 0 < H*(H*L) := by positivity
    nlinarith only [this]
  calc
    _ ≤ 2*(H^3*W*(2*H^2*L)^(d+1)) := by gcongr
    _ = L^(d+1)*(width d H*W) := by rw [mul_pow,width];ring
    _ = _ := by rw [← hL]

theorem sizes (hH : 100*(12+3*d+(d+1)*B) ≤ H) (hL : 1 ≤ L) (hw : 1 ≤ W) :
    8*(W+2) ≤ H^3*W ∧ 100*(L+(d+1)*B*L+1) ≤ H*L ∧
    100*(10+3*d)*W*(H*(H*L)) ≤ H^3*W*(H*L) := by
  have hh : 24 ≤ H := by omega
  have h1 : 24 ≤ H^3 := hh.trans (Nat.le_self_pow (by decide) H)
  refine ⟨by have := Nat.mul_le_mul_right W h1;omega,?_,?_⟩
  · have hl := Nat.mul_le_mul_right L (show 100*(2+(d+1)*B) ≤ H by omega)
    nlinarith only [hL,hl]
  · have h2 := (show 100*(10+3*d) ≤ H by omega).trans (Nat.le_self_pow (by decide : 2 ≠ 0) H)
    calc
      _ ≤ H^2*W*(H*(H*L)) := by gcongr
      _ = _ := by ring

end SmoothConvergents.Fixed

module

public import SmoothConvergents.LogDirection

@[expose] public section
noncomputable section
namespace SmoothConvergents.Fixed
open Finset


variable {p d B H L W V : ℕ} [Fact p.Prime] {Q : Fin (d+1) → ℕ}

theorem no_relation
    (he : H = rounds d B) (hl : L = width d H)
    (hQ : ∀ i, ValGe p 3 ((Q i:ℚ)-1)) (hq : ∀ i, Q i ≤ 2^B)
    (h0 : ∀ i, Q i ≠ 0) (hu : Function.Injective (fun u : Fin (d+1) → ℕ => ∏ i, Q i ^ u i))
    (hw : H*(H*L) ≤ W) (hw' : L^(d+1)*L ≤ W)
    (hV : 2 * (2^H * (H^3 * W) * (H*L)) ≤ V)
    (u v : Fin (d+1) → ℕ) (hne : u 0 ≠ v 0)
    (hx : ∀ i, u i ≤ 2^W) (hy : ∀ i, v i ≤ 2^W)
    (hdvd : (p:ℤ)^V ∣ ((∏ i, (Q i:ℤ) ^ u i) - ∏ i, (Q i:ℤ) ^ v i)) :
    False := by
  have hH : 100*(12+3*d+(d+1)*B) ≤ H := he ▸ rounds_large d B
  have hh : 1 ≤ H := by omega
  have hL : 1 ≤ L := by
    rw [hl,width]
    exact Nat.mul_pos (by positivity) (by positivity)
  have hlw : L ≤ W := (Nat.le_mul_of_pos_left _ (by positivity)).trans hw'
  have hW := hL.trans hlw
  obtain ⟨hs,hd,hb⟩ := sizes hH hL hW
  have hlen := rounds_length d B he hl
  let b (i) : ℤ := (u i:ℤ)-v i
  have hb' (i) : |b i| ≤ 2^W := by
    have hx' : (u i:ℤ) ≤ 2^W := by exact_mod_cast hx i
    have hy' : (v i:ℤ) ≤ 2^W := by exact_mod_cast hy i
    unfold b;rw [abs_le];omega
  have hn : b 0 ≠ 0 := by unfold b;omega
  have hc : Fintype.card (Index d L) = L^(d+1) := by simp [Index]
  refine exclude (p:=p) (roots_small (L:=L) hq) (direction_small hb' hlw hW)
    (roots_inj hu) (root_ne h0) hw hs hd hb ?_ ?_ ?_ ?_
  · rw [hc];exact enough_rows hh hl W
  · rw [hc,← mul_assoc,two_mul,pow_add 2 W]
    exact Nat.mul_le_mul (hw'.trans Nat.lt_two_pow_self.le) Nat.lt_two_pow_self.le
  · rw [hc,← mul_assoc]
    exact Nat.mul_le_mul hlen (Nat.le_mul_of_pos_left _ (by positivity))
  intro m hm
  have hlog := linear_form_truncLog_valGe m V hQ hdvd
  rw [min_eq_right (by omega : 2*(m:ℤ) ≤ V)] at hlog
  exact data_from_logs hQ hq hb' hlw hW hn hlog

def pad (p d H L : ℕ) := p + H*(H*L) + L^(d+1)*L

def powerCost (H L Z : ℕ) := 2 * (2^H * (H^3 * Z) * (H*L))

omit [Fact p.Prime] in
theorem powerCost_pos (hH : 0 < H) (hL : 0 < L) (hp : 0 < p) :
    0 < powerCost H L (pad p d H L) := by unfold powerCost pad; positivity

end SmoothConvergents.Fixed

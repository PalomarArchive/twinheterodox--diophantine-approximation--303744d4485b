module

public import SmoothConvergents.Determinant
public import Mathlib.Tactic.IntervalCases

@[expose] public section
noncomputable section
namespace SmoothConvergents
open Real Filter

theorem order_four : orderOf (4 : ZMod 59049) = 19683 := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have ha : (4:ZMod 59049) ^ (3^8:ℕ) ≠ 1 := by
    rw [← Nat.cast_ofNat (R:=ZMod 59049) (n:=4),← Nat.cast_pow,← Nat.cast_one (R:=ZMod 59049),
      Ne,ZMod.natCast_eq_natCast_iff]
    decide +kernel
  have hb : (4:ZMod 59049) ^ (3^(8+1):ℕ) = 1 := by
    rw [← Nat.cast_ofNat (R:=ZMod 59049) (n:=4),← Nat.cast_pow,← Nat.cast_one (R:=ZMod 59049),
      ZMod.natCast_eq_natCast_iff]
    decide +kernel
  exact orderOf_eq_prime_pow ha hb

theorem exponent_divisible (a b : ℕ) (h : Signed 59049 (2^a*5^b) 1) :
    19683 ∣ a + 2453*b := by
  have he : (2:ZMod 59049) ^ (2453:ℕ) = 5 := by
    rw [← Nat.cast_ofNat (R:=ZMod 59049) (n:=2),← Nat.cast_pow,
      ← Nat.cast_ofNat (R:=ZMod 59049) (n:=5),ZMod.natCast_eq_natCast_iff]
    decide +kernel
  have hu := (ZMod.natCast_eq_natCast_iff ..).mpr h.square
  push_cast at hu
  rw [← order_four]
  apply orderOf_dvd_of_pow_eq_one
  rw [show (4:ZMod 59049) = 2^2 by norm_num,← pow_mul,mul_comm (2:ℕ),pow_mul,
    pow_add,pow_mul,he]
  simpa using hu

theorem concrete_minimum {a b : ℕ} (h : Signed 59049 (2^a*5^b) 1) (hne : 0 < a+b) :
    2^59*5^8 ≤ 2^a*5^b := by
  have hd := exponent_divisible a b h
  by_cases ha : 78 ≤ a
  · exact (by decide : 2^59*5^8 ≤ (2:ℕ)^78).trans
      ((Nat.pow_le_pow_right (by decide) ha).trans (Nat.le_mul_of_pos_right _ (by positivity)))
  by_cases hb : 34 ≤ b
  · exact (by decide : 2^59*5^8 ≤ (5:ℕ)^34).trans
      ((Nat.pow_le_pow_right (by decide) hb).trans (Nat.le_mul_of_pos_left _ (by positivity)))
  obtain ⟨k,hk⟩ := hd
  have hk' : k ≤ 4 := by omega
  have h' : a = 59 ∧ b = 8 := by interval_cases k <;> omega
  rw [h'.1,h'.2]


theorem powers_two_minimum :
    (10^5920 ≤ (2:ℕ)^19667 ∧ (2:ℕ)^19667 < 10^5921) ∧
    (∃ x : ℝ, Irrational x ∧ Transition x 65536 59049 (2^19667)) ∧
    (∀ x : ℝ, Irrational x → ∀ k, Transition x 65536 59049 (2^k) → 19667 ≤ k) := by
  refine ⟨by decide +kernel,?_,?_⟩
  · apply (cylinder_iff _ _ _ (by decide) (by decide +kernel)).2
    right
    rw [← add_eq_zero_iff_eq_neg,← Nat.cast_add,ZMod.natCast_eq_zero_iff]
    decide +kernel
  intro x hx k ht
  have hs := necessary hx ht
  rw [show 65536 = (2:ℕ)^16 by decide,← pow_add] at hs
  have hd := exponent_divisible (16+k) 0 (by simpa using hs)
  omega

theorem with_five_minimum :
    (10^18 ≤ (2:ℕ)^43*5^8 ∧ (2:ℕ)^43*5^8 < 10^19) ∧
    (∃ x : ℝ, Irrational x ∧ Transition x 65536 59049 (2^43*5^8)) ∧
    (∀ x : ℝ, Irrational x → ∀ a b : ℕ, Transition x 65536 59049 (2^a*5^b) →
      2^43*5^8 ≤ 2^a*5^b) := by
  refine ⟨by decide,?_,?_⟩
  · apply (cylinder_iff _ _ _ (by decide) (by decide)).2
    right
    rw [← add_eq_zero_iff_eq_neg,← Nat.cast_add,ZMod.natCast_eq_zero_iff]
    decide +kernel
  intro x hx a b ht
  have hs := necessary hx ht
  rw [show 65536 = (2:ℕ)^16 by decide,← mul_assoc,← pow_add] at hs
  have hm := concrete_minimum hs (by omega)
  rw [pow_add,mul_assoc,show 59 = 16+43 by decide,pow_add,mul_assoc] at hm
  exact Nat.le_of_mul_le_mul_left hm (by decide)


theorem shorter_prefix {x : ℝ} (hl : 11/8 < x) (hu : x < 7/5) :
    Transition x 4 3 5 := by
  let t := (4-3*x)/(5*x-7)
  have hd : 5*x-7 < 0 := by linarith
  have ht : 1 < t := (lt_div_iff_of_neg hd).mpr (by linarith)
  have he : t*(5*x-7) = 4-3*x := div_mul_cancel₀ _ hd.ne
  have hp : x = point 4 3 7 5 t := by
    unfold point
    push_cast
    apply (eq_div_iff (by linarith : 5*t+3 ≠ 0)).mpr
    linarith
  rw [hp]
  have hr : Neighbors (4:ℕ) (3:ℕ) 7 (5:ℕ) := by unfold Neighbors;norm_num
  apply transition_of_next (by decide) hr
  simpa using cylinder 4 3 7 5 (by decide) hr t ht

theorem simultaneous_minimum :
    (∃ x : ℝ, Irrational x ∧ Transition x 4 3 5 ∧ Transition x 81920 59049 (2^45*5^7)) ∧
    (∀ x : ℝ, Irrational x → ∀ a b : ℕ, Transition x 81920 59049 (2^a*5^b) →
      2^45*5^7 ≤ 2^a*5^b) := by
  constructor
  · have hs : Signed 59049 (81920*(2^45*5^7)) 1 := by
      right
      rw [← add_eq_zero_iff_eq_neg,← Nat.cast_add,ZMod.natCast_eq_zero_iff]
      decide +kernel
    obtain ⟨x,hx⟩ := patch 81920 59049 (2^45*5^7) (by decide) (by decide) hs
    obtain ⟨y,hy,ht,hd⟩ := dense_irrational.inter_nhds_nonempty hx
    refine ⟨y,hy,?_,ht⟩
    obtain ⟨hl,hu⟩ := abs_lt.mp hd
    norm_num at hl hu
    apply shorter_prefix <;> linarith
  intro x hx a b ht
  have hs := necessary hx ht
  rw [show 81920*(2^a*5^b) = 2^(14+a)*5^(1+b) by rw [pow_add,pow_add];ring] at hs
  have hm := concrete_minimum hs (by omega)
  rw [show 59 = 14+45 by decide,show 8 = 1+7 by decide,pow_add,pow_add,pow_add,pow_add] at hm
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 81920)
  convert hm using 1; ring

end SmoothConvergents

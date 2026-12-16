module

public import SmoothConvergents.Determinant

@[expose] public section
noncomputable section
namespace SmoothConvergents
open Real Filter

theorem majorant {x : ℝ} (hx : Irrational x) (h : 1 < x) (n : ℕ) :
    (1:ℚ) ≤ x.convergent n := by
  have ha : (1:ℚ) ≤ ⌊x⌋ := by
    exact_mod_cast (show (1:ℤ) ≤ ⌊x⌋ from Int.le_floor.mpr (by simpa using h.le))
  cases n with
  | zero => rwa [Real.convergent_zero]
  | succ n =>
    rw [Real.convergent_succ]
    obtain ⟨hy,hy'⟩ := irrational_step hx
    exact ha.trans (le_add_of_nonneg_right (inv_pos.mpr (positive_convergent hy hy' n)).le)

theorem numerator_bound {x : ℝ} (hx : Irrational x) (n : ℕ) :
    (x.convergent n).num.natAbs ≤ (⌊x⌋.natAbs+1)*(x.convergent n).den := by
  have hm : |x.convergent n| ≤ (⌊x⌋.natAbs:ℚ)+1 := by
    have hu : |(⌊x⌋:ℚ)| = (⌊x⌋.natAbs:ℚ) := by
      rw [← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs]
    cases n with
    | zero => rw [Real.convergent_zero,hu];simp
    | succ n =>
      obtain ⟨hy,hy'⟩ := irrational_step hx
      rw [Real.convergent_succ]
      apply (abs_add_le _ _).trans
      rw [hu,abs_of_pos (inv_pos.mpr (positive_convergent hy hy' n))]
      exact add_le_add_right (inv_le_one_of_one_le₀ (majorant hy hy' n)) _
  have hd := (x.convergent n).den_pos
  have ht : |((x.convergent n).num:ℚ)| =
      ((x.convergent n).num.natAbs:ℚ) := by
      rw [← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs]
  have hr := (Rat.num_div_den (x.convergent n))
  generalize x.convergent n = u at *
  have : |(u.num:ℚ)/u.den| ≤ (⌊x⌋.natAbs:ℚ)+1 := by rwa [hr]
  rw [abs_div,ht,abs_of_pos (by positivity : 0 < (u.den:ℚ)),div_le_iff₀ (by positivity)] at this
  exact_mod_cast this

theorem step_growth {x : ℝ} (hx : Irrational x) (n : ℕ) :
    (x.convergent n).den ≤ (x.convergent (n+1)).den ∧
      (1 < x → (x.convergent n).num < (x.convergent (n+1)).num) := by
  induction n generalizing x with
  | zero =>
    obtain ⟨hy,ht⟩ := irrational_step hx
    obtain ⟨hd,hn⟩ := prepend_pair ⌊x⌋ (positive_convergent hy ht 0)
    have hp := Rat.num_pos.mpr (positive_convergent hy ht 0)
    rw [Real.convergent_succ,Real.convergent_zero]
    constructor
    · simp only [Rat.den_intCast]
      omega
    intro h
    have ha : (1:ℤ) ≤ ⌊x⌋ := Int.le_floor.mpr (by simpa using h.le)
    have hd' := (((Int.fract x)⁻¹).convergent 0).den_pos
    rw [hn,Rat.num_intCast]
    nlinarith
  | succ n ih =>
    obtain ⟨hy,ht⟩ := irrational_step hx
    obtain ⟨hd,hn⟩ := prepend_pair ⌊x⌋ (positive_convergent hy ht n)
    obtain ⟨hd',hn'⟩ := prepend_pair ⌊x⌋ (positive_convergent hy ht (n+1))
    obtain ⟨hl,hm⟩ := ih hy
    have he := hm ht
    rw [Real.convergent_succ x (n+1),Real.convergent_succ x n]
    refine ⟨by omega,fun h ↦ ?_⟩
    have ha : (1:ℤ) ≤ ⌊x⌋ := Int.le_floor.mpr (by simpa using h.le)
    rw [hn,hn']
    exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left he (by omega)) (by exact_mod_cast hl)

theorem next_larger {x : ℝ} (hx : Irrational x) (n : ℕ) (hq : 1 < (x.convergent n).den) :
    (x.convergent n).den < (x.convergent (n+1)).den := by
  cases n with
  | zero => simp [Real.convergent_zero] at hq
  | succ n =>
    obtain ⟨hy,ht⟩ := irrational_step hx
    obtain ⟨hd,_⟩ := prepend_pair ⌊x⌋ (positive_convergent hy ht n)
    obtain ⟨hd',_⟩ := prepend_pair ⌊x⌋ (positive_convergent hy ht (n+1))
    have he := (step_growth hy n).2 ht
    rw [Real.convergent_succ x (n+1),Real.convergent_succ x n]
    omega

end SmoothConvergents

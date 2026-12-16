module

public import SmoothConvergents.Truncated
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import Mathlib.NumberTheory.Chebyshev

@[expose] public section
noncomputable section
namespace SmoothConvergents.Fixed
open Finset Polynomial


/-- An integer with at most the indicated binary size. -/
def Small (x : ℚ) (E : ℕ) := ∃ z : ℤ, (z:ℚ) = x ∧ |z| ≤ 2^E

variable {x y : ℚ} {a b W : ℕ}

theorem Small.zero (e : ℕ) : Small 0 e := ⟨0,by simp,by simp⟩

theorem Small.one (e : ℕ) : Small 1 e :=
  ⟨1,by simp,by simpa using (one_le_pow₀ (show (1:ℤ) ≤ 2 by decide) (n:=e))⟩

theorem Small.mono (h : Small x a) (he : a ≤ b) : Small x b := by
  obtain ⟨z,rfl,hz⟩ := h
  exact ⟨z,rfl,hz.trans (by gcongr;norm_num)⟩

theorem Small.sub (h : Small x a) (k : Small y a) : Small (x-y) (a+1) := by
  obtain ⟨z,rfl,hz⟩ := h
  obtain ⟨w,rfl,hw⟩ := k
  exact ⟨z-w,by push_cast;rfl,(abs_sub z w).trans (by rw [pow_succ];omega)⟩

theorem Small.add (h : Small x a) (k : Small y a) : Small (x+y) (a+1) := by
  obtain ⟨z,rfl,hz⟩ := h
  obtain ⟨w,rfl,hw⟩ := k
  exact ⟨z+w,by push_cast;rfl,(abs_add_le z w).trans (by rw [pow_succ];omega)⟩

theorem Small.mul (h : Small x a) (k : Small y b) : Small (x*y) (a+b) := by
  obtain ⟨z,rfl,hz⟩ := h
  obtain ⟨w,rfl,hw⟩ := k
  exact ⟨z*w,by push_cast;rfl,by rw [abs_mul,pow_add];gcongr⟩

theorem Small.pow (h : Small x a) (t) : Small (x^t) (a*t) := by
  obtain ⟨z,rfl,hz⟩ := h
  exact ⟨z^t,by push_cast;rfl,by rw [abs_pow,pow_mul];gcongr⟩

theorem small_sum {ι : Type} (s : Finset ι) (f : ι → ℚ) (hs : #s ≤ 2^b)
    (h : ∀ i ∈ s, Small (f i) a) : Small (∑ i ∈ s, f i) (b+a) := by
  classical
  unfold Small at h
  choose! z hz he using h
  refine ⟨∑ i ∈ s, z i,by rw [Int.cast_sum]; exact sum_congr rfl hz,?_⟩
  apply (abs_sum_le_sum_abs ..).trans
  apply (sum_le_sum he).trans
  simp only [sum_const,nsmul_eq_mul,pow_add]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hs) (by positivity)

def scale (W : ℕ) := Nat.lcmUpto W

theorem scale_pos (W : ℕ) : 0 < scale W := Nat.lcmUpto_pos _

theorem scale_upper (W : ℕ) : scale W ≤ 2^(10*W) := by
  have h := Chebyshev.psi_le_const_mul_self (Nat.cast_nonneg W)
  rw [Chebyshev.psi_eq_log_lcmUpto] at h
  have h2 : 1/2 ≤ Real.log 2 := by
    have hh := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)
    linarith
  have h4 : Real.log 4 = 2*Real.log 2 := by
    rw [show (4:ℝ) = 2^2 by norm_num,Real.log_pow];norm_num
  have hh : (scale W : ℝ) ≤ 2^(10*W) := by
    apply (Real.log_le_log_iff (by exact_mod_cast scale_pos W) (by positivity)).mp
    rw [Real.log_pow]
    push_cast
    rw [h4] at h
    unfold scale
    nlinarith
  exact_mod_cast hh

theorem step_size {k : ℕ} (hk : 0 < k) (hu : k ≤ W) :
    Small ((scale W : ℚ) * (k:ℚ)⁻¹) (10*W) := by
  have hd : k ∣ scale W :=
    Finset.dvd_lcm (f:=id) (Finset.mem_Icc.mpr ⟨hk,hu⟩)
  obtain ⟨z,hz⟩ := hd
  have h := (Nat.le_mul_of_pos_left z hk).trans (hz.ge.trans (scale_upper W))
  refine ⟨↑z,?_,by rw [abs_of_nonneg (by positivity)];exact_mod_cast h⟩
  rw [hz]
  push_cast
  field_simp

end SmoothConvergents.Fixed

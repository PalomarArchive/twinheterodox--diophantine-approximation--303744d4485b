module

public import SmoothConvergents.Truncated

@[expose] public section
noncomputable section
namespace SmoothConvergents.Fixed
open Finset Polynomial


def polyExp (m : ℕ) (a : ℚ) : ℚ[X] :=
  ∑ k ∈ range m, C (a^k / k.factorial) * X^k

theorem coeff_polyExp (m : ℕ) (a : ℚ) (k : ℕ) :
    (polyExp m a).coeff k = if k < m then a^k / k.factorial else 0 := by
  rw [polyExp,finset_sum_coeff]
  by_cases hk : k < m
  · rw [sum_eq_single_of_mem k (mem_range.mpr hk),ite_eq_left hk]
    · simp
    · intro j _ h
      simp [h.symm]
  rw [ite_eq_right hk]
  refine sum_eq_zero fun j hj => ?_
  have h : k ≠ j := by have := mem_range.mp hj; omega
  simp [h]


theorem degree_polyExp {m : ℕ} (hm : 0 < m) (a : ℚ) :
    (polyExp m a).natDegree < m := by
  by_contra! hh
  have hn : polyExp m a ≠ 0 := by
    intro he
    have := coeff_polyExp m a 0
    simp [he,hm] at this
  exact leadingCoeff_ne_zero.mpr hn (by rw [leadingCoeff,coeff_polyExp,ite_eq_right hh.not_gt])

theorem eval_polyExp (m : ℕ) (a x : ℚ) :
    (polyExp m a).eval x = truncExp m (x*a) := by
  rw [polyExp,eval_finset_sum,truncExp]
  refine sum_congr rfl fun i _ => ?_
  rw [eval_mul,eval_C,eval_pow,eval_X,mul_pow]
  ring

theorem jet_polyExp (m t : ℕ) (a : ℚ) :
    hasseDeriv t (polyExp m a) = C (a^t/t.factorial) * polyExp (m-t) a := by
  ext n
  rw [hasseDeriv_coeff,coeff_polyExp,coeff_C_mul,coeff_polyExp]
  by_cases h : n+t < m
  · rw [ite_eq_left h,ite_eq_left (by omega),pow_add]
    have hc : (((n+t).choose t:ℕ):ℚ) * n.factorial * t.factorial =
        ((n+t).factorial:ℚ) := by exact_mod_cast Nat.add_choose_mul_factorial_mul_factorial n t
    field_simp
    linear_combination a ^ n * a ^ t * hc
  · rw [ite_eq_right h,ite_eq_right (by omega),mul_zero,mul_zero]


variable {p : ℕ} [Fact p.Prime] {m : ℕ} {a r : ℚ}

theorem ValGe.mul0 {x y : ℚ} {k : ℤ} (hx : ValGe p k x) (hy : ValGe p 0 y) :
    ValGe p k (x*y) := by simpa using valGe_mul hx hy

theorem ValGe.lmul0 {x y : ℚ} {k : ℤ} (hx : ValGe p k x) (hy : ValGe p 0 y) :
    ValGe p k (y*x) := by simpa using valGe_mul hy hx

theorem ValGe.pow0 {x : ℚ} (hx : ValGe p 0 x) (s : ℕ) :
    ValGe p 0 (x^s) := by simpa using valGe_pow hx s

theorem ValGe.diffPow {x y : ℚ} {k : ℤ} (h : ValGe p k (x-y))
    (hx : ValGe p 0 x) (hy : ValGe p 0 y) (s : ℕ) :
    ValGe p k (x^s-y^s) := by
  induction s with
  | zero => simp [valGe_zero]
  | succ s ih =>
    rw [show x^(s+1)-y^(s+1) = (x^s-y^s)*x + y^s*(x-y) by ring]
    exact valGe_add (ih.mul0 hx) (h.lmul0 (hy.pow0 s))

theorem trunc_less (ha : ValGe p 3 a) (m k : ℕ) :
    ValGe p (2*((m:ℤ)-k)) (truncExp (m-k) a - truncExp m a) := by
  unfold truncExp
  rw [← sum_range_add_sum_Ico _ (Nat.sub_le m k),sub_add_cancel_left]
  apply valGe_neg
  refine valGe_sum fun i hi => valGe_mono ?_ (valGe_pow_div_factorial ha i)
  have := (mem_Ico.mp hi).1
  omega

def ModelsExp (p m : ℕ) (a r : ℚ) :=
  ValGe p 3 a ∧ ∀ s : ℕ, ValGe p (2 * (m:ℤ)) (truncExp m (s*a) - r^s)

theorem ModelsExp.jet (h : ModelsExp p m a r) (t s : ℕ) :
    ValGe p (2 * ((m:ℤ)-t))
    ((hasseDeriv t (polyExp m a)).eval (s:ℚ) - (a^t/t.factorial)*r^s) := by
  rw [jet_polyExp,eval_mul,eval_C,eval_polyExp,← mul_sub]
  have hh := trunc_less (h.1.lmul0 (valGe_nat_zero s)) m t
  have ha := valGe_pow_div_factorial h.1 t
  refine ValGe.lmul0 ?_ (valGe_mono (by omega) ha)
  rw [← sub_add_sub_cancel _ (truncExp m (s*a))]
  exact valGe_add hh (valGe_mono (by omega) (h.2 s))

theorem models_prod {n : ℕ} (m : ℕ) {Q : Fin n → ℕ}
    (hQ : ∀ i, ValGe p 3 ((Q i:ℚ) - 1)) (w : Fin n → ℕ) :
    ModelsExp p m (∑ i, (w i:ℚ)*truncLog m ((Q i:ℚ)-1)) (∏ i, (Q i:ℚ) ^ w i) := by
  refine ⟨valGe_sum fun i _ => (valGe_truncLog (hQ i) m).lmul0 (valGe_nat_zero _),?_⟩
  intro s
  rw [mul_sum,← prod_pow]
  simp_rw [← mul_assoc, mul_comm (s:ℚ)]
  simpa only [Nat.cast_mul,pow_mul] using
    exp_prod_valGe m hQ (fun i => w i*s)

end SmoothConvergents.Fixed

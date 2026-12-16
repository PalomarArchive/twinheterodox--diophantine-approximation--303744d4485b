module

public import SmoothConvergents.Count

@[expose] public section
noncomputable section
namespace SmoothConvergents
open Real Filter Finset


/-- Lower limit expressed by eventual and frequent bounds. -/
def Exponent (p : ℕ) (N : ℕ → ℕ) (α : ℝ) :=
  (∀ b < α, ∀ᶠ v : ℕ in atTop, b*(v*log p) < log (log (N v))) ∧
  (∀ b > α, ∃ᶠ v : ℕ in atTop, log (log (N v)) < b*(v*log p))

theorem surplus (p : ℕ) (N : ℕ → ℕ) (hp : p.Prime) (α : ℝ) (hα : 0 < α)
    (he : Exponent p N α) (hN : ∀ v, 1 < N v) (K : ℕ) :
    ∀ᶠ v : ℕ in atTop, (2*p^v)^K < N v := by
  have hx := log_prime hp
  have hp' := hp.pos
  let t := α/2*log p
  have ht : 1 < exp t := one_lt_exp_iff.mpr (by unfold t;positivity)
  have hh := ((tendsto_pow_const_div_const_pow_of_one_lt 1 ht).mul_const
    ((K:ℝ)*(log 2+log p)))
  rw [zero_mul] at hh
  filter_upwards [hh.eventually (gt_mem_nhds zero_lt_one),he.1 _ (half_lt_self hα),
    eventually_ge_atTop 1] with v hv hl hv'
  have hk : (v:ℝ)*((K:ℝ)*(log 2+log p)) < (exp t)^v := by
    simp only [pow_one] at hv
    rwa [div_mul_eq_mul_div,div_lt_iff₀ (by positivity),one_mul] at hv
  have hn : 0 < log (N v) := log_pos (by exact_mod_cast hN v)
  have h₁ : (exp t)^v < log (N v) := by
    rw [← exp_nat_mul,← lt_log_iff_exp_lt hn]
    unfold t;linarith
  have hn' : 0 < (N v:ℝ) := by
    by_contra! hm
    have : (N v:ℝ) = 0 := le_antisymm hm (Nat.cast_nonneg _)
    rw [this,log_zero] at hn;linarith
  have hu : (2*(p:ℝ)^v)^K < N v := by
    rw [← log_lt_log_iff (by positivity) hn',log_pow,log_mul (by positivity) (by positivity),log_pow]
    linarith [mul_le_mul_of_nonneg_right (show (1:ℝ) ≤ v by exact_mod_cast hv')
      (show (0:ℝ) ≤ K*log 2 by positivity)]
  exact_mod_cast hu

theorem near (p : ℕ) (F : Finset ℕ) (N : ℕ → ℕ) (hp : SystemOfPrimes p F)
    (hm : Minima p F N) (α : ℝ) (hα : 0 ≤ α) (ha : α < 1) (he : Exponent p N α)
    (D : ℕ) (b : ℝ) (hb : α < b) :
    ∃ᶠ w : ℕ in atTop, Rich F (N w) D ∧ log (log (N w)) < b*(w*log p) := by
  obtain ⟨c,hc,hu⟩ := exists_between (lt_min hb ha)
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hu
  have hx := log_prime hp.1
  have ht := (tendsto_natCast_atTop_atTop (R:=ℝ)).atTop_mul_const hx
  have hd : 0 < (loss p F D:ℝ) := by have := hp.1.pos;unfold loss;positivity
  have hs : ∀ᶠ v : ℕ in atTop, ∀ r ∈ F,
      log (loss p F D) - log (rate p r) < (1-c)*(v*log p) :=
    (eventually_all_finite F.finite_toSet).mpr fun r _ ↦
      (ht.const_mul_atTop (sub_pos.mpr h₂)).eventually (eventually_gt_atTop _)
  have hz (v : ℕ) : 0 < log (N v) := log_pos (by exact_mod_cast (hm v).1.1)
  rw [frequently_atTop]
  intro m
  obtain ⟨v,hv,hl,hh,hk⟩ := ((he.2 c hc).and_eventually
    (hs.and (((ht.const_mul_atTop (sub_pos.mpr h₁)).eventually
      (eventually_gt_atTop (log (loss p F D)))).and (eventually_ge_atTop (max m 1))))).exists
  have hh' : log (loss p F D) < (b-c)*(v*log p) := hh
  have hblock (r : ℕ) (hr : r ∈ F) : (loss p F D:ℝ)*log (N v) < rate p r*(p:ℝ)^v := by
    have hr' := rate_pos hp.1 (hp.2.2 r hr).1
    have hp' := hp.1.pos
    rw [← log_lt_log_iff (mul_pos hd (hz _)) (by positivity),
      log_mul hd.ne' (hz v).ne',log_mul hr'.ne' (by positivity),log_pow]
    linarith [hl r hr]
  obtain ⟨w,hw,hr,hcost⟩ := rich_block p F N hp hm D v (by omega) hblock
  have hle := log_le_log (by exact_mod_cast (by have := (hm w).1.1;omega : 0 < N w) : 0 < (N w:ℝ))
    (Nat.cast_le.mpr hcost)
  rw [Nat.cast_pow,log_pow] at hle
  have hh'' := log_le_log (hz w) hle
  rw [log_mul hd.ne' (hz _).ne'] at hh''
  have hs' := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr hw : (v:ℝ) ≤ w) hx.le) (hα.trans hb.le)
  exact ⟨w,by omega,hr,by linarith⟩

end SmoothConvergents

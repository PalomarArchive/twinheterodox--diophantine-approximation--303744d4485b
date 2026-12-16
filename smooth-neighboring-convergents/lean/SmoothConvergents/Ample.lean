module

public import SmoothConvergents.Near
public import SmoothConvergents.Pigeonhole

@[expose] public section
noncomputable section
namespace SmoothConvergents
open Real Filter Finset

variable {p v K : ℕ} {F : Finset ℕ} {N : ℕ → ℕ}

theorem beats_linear {X c : ℝ} (hc : 0 < c) (C : ℝ) (hX : 1 < X) :
    ∀ᶠ v : ℕ in atTop, C*v < c*X^v := by
  have h := (tendsto_pow_const_div_const_pow_of_one_lt 1 hX).const_mul C
  rw [mul_zero] at h
  filter_upwards [h.eventually (gt_mem_nhds hc)] with v hv
  have h' : C*((v:ℝ)^1/X^v) < c := hv
  rwa [pow_one,← mul_div_assoc,div_lt_iff₀ (pow_pos (by linarith) _)] at h'

theorem tame_growth (hp : p.Prime) (K : ℕ) {b : ℝ} (hb : 0 < b) :
    ∀ᶠ v : ℕ in atTop, ∀ n : ℕ, 1 < n → n ≤ p^(K*v) →
      log (log n) < b*(v*log p) := by
  have hl := log_prime hp
  have ht := beats_linear zero_lt_one ((K:ℝ)*log p) (one_lt_exp_iff.mpr (mul_pos hb hl))
  filter_upwards [ht] with v hv
  intro n hn hle
  have hn' : 1 < (n:ℝ) := by exact_mod_cast hn
  have hh := log_le_log (by linarith : 0 < (n:ℝ)) (Nat.cast_le.mpr hle)
  rw [Nat.cast_pow,log_pow,Nat.cast_mul] at hh
  rw [one_mul,← exp_nat_mul] at hv
  rw [log_lt_iff_lt_exp (log_pos hn'),show b*(v*log p) = v*(b*log p) by ring]
  exact lt_of_le_of_lt (by linarith) hv

theorem rich_after_low (hp : SystemOfPrimes p F) (hm : Minima p F N) (K D : ℕ) :
    ∀ᶠ z : ℕ in atTop, N z ≤ p^(K*z) →
      ∃ w > z, Rich F (N w) D ∧ N w ≤ p^((K*(2*p)*loss p F D)*z) := by
  let M := K*(2*p)*loss p F D
  have hl : ∀ᶠ z : ℕ in atTop, ∀ r ∈ F, ((M:ℝ)*log p)*z < rate p r*(p:ℝ)^z :=
    (eventually_all_finite F.finite_toSet).mpr fun r hr ↦
      beats_linear (rate_pos hp.1 (hp.2.2 r hr).1) _ (by exact_mod_cast hp.1.one_lt)
  filter_upwards [hl,eventually_ge_atTop 1] with z hz hz'
  intro hs
  have hb : N (z+1)^loss p F D ≤ p^(M*z) := by
    have he := (hm.next hp.1 hz').trans (Nat.pow_le_pow_left hs _)
    apply (Nat.pow_le_pow_left he _).trans
    rw [← pow_mul,← pow_mul]
    unfold M
    exact le_of_eq (congrArg (p^·) (by ring))
  have hh : 0 < ((N (z+1)^loss p F D:ℕ):ℝ) := by
    have hn : 0 < N (z+1) := Nat.zero_lt_of_lt (hm _).1.1
    positivity
  have hlog := log_le_log hh (Nat.cast_le.mpr hb)
  rw [Nat.cast_pow,Nat.cast_pow,log_pow,log_pow,Nat.cast_mul] at hlog
  have hr (r : ℕ) (hr : r ∈ F) :
      (loss p F D:ℝ)*log (N (z+1)) < rate p r*(p:ℝ)^(z+1) := by
    apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (by exact_mod_cast hp.1.one_lt.le : (1:ℝ) ≤ p) (Nat.le_succ z))
      (rate_pos hp.1 (hp.2.2 r hr).1).le)
    linarith [hz r hr]
  obtain ⟨w,hw,h₁,h₂⟩ := rich_block p F N hp hm D (z+1) (by omega) hr
  exact ⟨w,hw,h₁,h₂.trans hb⟩


/-- An exact product large enough for division, arbitrarily close to the
lower-limit rate. No strict positivity assumption on the rate is used. -/
theorem ample (hp : SystemOfPrimes p F) (hm : Minima p F N)
    {α b : ℝ} (hα : 0 ≤ α) (ha : α < 1) (he : Exponent p N α)
    (K D : ℕ) (hb : α < b) :
    ∃ᶠ w : ℕ in atTop, (Rich F (N w) D ∧ log (log (N w)) < b*(w*log p)) ∧
      p^(K*w) < N w := by
  classical
  by_contra h
  let M := K*(2*p)*loss p F D
  obtain ⟨m,hh⟩ := eventually_atTop.mp ((not_frequently.mp h).and
    ((rich_after_low hp hm K D).and (tame_growth hp.1 M (hα.trans_lt hb))))
  let Low (z : ℕ) := N z ≤ p^(K*z)
  obtain ⟨w,hw,hr⟩ := frequently_atTop.mp (near p F N hp hm α hα ha he D b hb) m
  have hlow : Low w := le_of_not_gt fun ht ↦ (hh w hw).1 ⟨hr,ht⟩
  obtain ⟨v,hv,hbig⟩ := frequently_atTop.mp (large_products hp hm (M+K)) w
  let z := Nat.findGreatest Low v
  have hz : m ≤ z := hw.trans (Nat.le_findGreatest hv hlow)
  have hz' : z ≤ v := Nat.findGreatest_le v
  have hzl : Low z := Nat.findGreatest_spec hv hlow
  obtain ⟨s,hs,hr',hle⟩ := (hh z hz).2.1 hzl
  have h₁ : s ≤ v := by
    apply le_of_not_gt
    intro ht
    have h₂ := (hm.mono ht.le).trans hle
    exact hbig.not_ge (h₂.trans (Nat.pow_le_pow_right hp.1.pos
      (Nat.mul_le_mul (show M ≤ M+K by omega) hz')))
  have h₂ := (hh s (hz.trans hs.le)).2.2 _ (hm s).1.1 (hle.trans
    (Nat.pow_le_pow_right hp.1.pos (Nat.mul_le_mul_left M hs.le)))
  have h₃ : Low s := le_of_not_gt fun ht ↦ (hh s (hz.trans hs.le)).1 ⟨⟨hr',h₂⟩,ht⟩
  exact Nat.findGreatest_is_greatest hs h₁ h₃

end SmoothConvergents

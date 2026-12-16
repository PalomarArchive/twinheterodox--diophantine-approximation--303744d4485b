module

public import SmoothConvergents.Half

@[expose] public section
noncomputable section
namespace SmoothConvergents
open Real Filter Finset

theorem exponent_exists (p : ℕ) (F : Finset ℕ) (N : ℕ → ℕ) (hp : SystemOfPrimes p F)
    (hm : Minima p F N) : ∃ α : ℝ, Exponent p N α ∧ 0 ≤ α ∧ α ≤ 1/2 := by
  let T : Set ℝ := {c | ∀ᶠ v : ℕ in atTop, c*(v*log p) < log (log (N v))}
  have h₀ : (0:ℝ) ∈ T := by
    obtain ⟨m,h⟩ := exists_nat_gt (exp 1)
    filter_upwards [eventually_ge_atTop (m+1)] with v hv
    have hq : v < p^v := Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left hp.1.two_le v)
    have hN := (hm v).1.large
    have ht : exp 1 < (N v:ℝ) := h.trans_le (Nat.cast_le.mpr (by omega))
    rw [zero_mul]
    exact log_pos ((lt_log_iff_exp_lt (lt_trans (exp_pos _) ht)).mpr ht)
  have ht : (1/2:ℝ) ∈ upperBounds T := fun c hc ↦ rate_ceiling p F N hp hm c hc
  have hn : T.Nonempty := ⟨_,h₀⟩
  refine ⟨sSup T,⟨?_,?_⟩,le_csSup ⟨_,ht⟩ h₀,csSup_le hn (fun _ h ↦ ht h)⟩
  · intro b hb
    obtain ⟨c,hc,hbc⟩ := exists_lt_of_lt_csSup hn hb
    filter_upwards [hc] with v hv
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hbc.le
      (mul_nonneg (Nat.cast_nonneg _) (log_prime hp.1).le)) hv
  intro b hb
  obtain ⟨c,hc,hbc⟩ := exists_between hb
  by_contra hh
  have hmem : c ∈ T := by
    filter_upwards [not_frequently.mp hh,eventually_gt_atTop 0] with v hv hv'
    exact lt_of_lt_of_le (mul_lt_mul_of_pos_right hbc
      (mul_pos (Nat.cast_pos.mpr hv') (log_prime hp.1))) (le_of_not_gt hv)
  exact hc.not_ge (le_csSup ⟨_,ht⟩ hmem)

theorem minima_exponent (p : ℕ) (F : Finset ℕ) (hp : SystemOfPrimes p F) :
    ∃ (N : ℕ → ℕ) (α : ℝ), Minima p F N ∧ Exponent p N α ∧ 0 ≤ α ∧ α ≤ 1/2 := by
  choose N hN using has_minimum p F hp
  obtain ⟨a,h⟩ := exponent_exists p F N hp hN
  exact ⟨N,a,hN,h⟩

end SmoothConvergents

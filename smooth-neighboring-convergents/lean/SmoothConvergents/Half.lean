module

public import SmoothConvergents.Exact

@[expose] public section
noncomputable section
namespace SmoothConvergents
open Real Filter Finset


theorem rate_ceiling (p : ℕ) (F : Finset ℕ) (N : ℕ → ℕ) (hp : SystemOfPrimes p F)
    (hm : Minima p F N) (α : ℝ) (he : ∀ᶠ v : ℕ in atTop, α*(v*log p) < log (log (N v))) : α ≤ 1/2 := by
  by_contra! h
  obtain ⟨r,hr,s,hs,hne⟩ := one_lt_card_iff_nontrivial.mp hp.2.1
  have hx : Primes p r s :=
    ⟨hp.1,(hp.2.2 r hr).1,(hp.2.2 s hs).1,(hp.2.2 r hr).2,(hp.2.2 s hs).2,hne⟩
  obtain ⟨C,_,hV⟩ := balanced p r s hx
  have ht := ((tendsto_natCast_atTop_atTop (R:=ℝ)).atTop_mul_const
    (log_prime hp.1)).const_mul_atTop (sub_pos.mpr h)
  obtain ⟨m,hu⟩ := eventually_atTop.mp (he.and
    (ht.eventually (eventually_gt_atTop (log (high p r s)))))
  obtain ⟨v,hv,_,hw⟩ := hV m
  obtain ⟨i,j,h1,h2,_,h3,h4⟩ := hw 0 0
  have hi : 0 < i := lt_of_lt_of_le (Nat.sqrt_pos.mpr (pow_pos hp.1.pos _)) h1
  have hj : 1 < smooth r s i j := (one_lt_pow₀ hx.2.1.one_lt hi.ne').trans_le
    (Nat.le_mul_of_pos_right _ (pow_pos hx.2.2.1.pos j))
  have hs' : Signed (p^v) (smooth r s i j) 1 := by
    simp only [zero_add] at h4
    exact Or.inl ((ZMod.natCast_eq_natCast_iff ..).mpr h4)
  have hle := (hm v).2 _ ⟨hj,((base_supported hx.2.1 hr).pow i).mul
    ((base_supported hx.2.2.1 hs).pow j),hs'⟩
  have hN : 1 < (N v:ℝ) := by exact_mod_cast (hm v).1.1
  have hh := log_le_log (log_pos hN) ((log_le_log (by linarith) (Nat.cast_le.mpr hle)).trans
    (upper_price hx i j h2 h3))
  have := hp.1.pos
  rw [log_mul (high_pos hx).ne' (by positivity),log_sqrt (by positivity),log_pow] at hh
  obtain ⟨hl,ht'⟩ := hu v hv
  change log (high p r s) < (α-1/2)*(v*log p) at ht'
  linarith

/-- Upper bound for the lower-limit exponent at any support containing
two allowed numerator primes. -/
theorem half (p : ℕ) (F : Finset ℕ) (N : ℕ → ℕ) (hp : SystemOfPrimes p F)
    (hm : Minima p F N) (α : ℝ) (he : Exponent p N α) : α ≤ 1/2 := by
  by_contra! h
  obtain ⟨b,hb,hb'⟩ := exists_between h
  exact hb.not_ge (rate_ceiling p F N hp hm b (he.1 b hb'))

end SmoothConvergents

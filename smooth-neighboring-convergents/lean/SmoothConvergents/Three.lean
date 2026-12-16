module

public import SmoothConvergents.Sharp

@[expose] public section
noncomputable section
namespace SmoothConvergents
open Real Filter Finset

def SupportExponent (F : Finset ℕ) (a : ℕ → ℝ) :=
  ∀ p ∈ F, ∃ N, Minima p (F.erase p) N ∧ Exponent p N (a p)

variable {F : Finset ℕ} {p q n Q : ℕ} {t : ℝ} {a : ℕ → ℝ}

theorem reduced_system (hF : ∀ p ∈ F, Nat.Prime p) (hc : F.card = 3)
    (hp : p ∈ F) : SystemOfPrimes p (F.erase p) := by
  refine ⟨hF p hp,by rw [card_erase_of_mem hp,hc];decide,?_⟩
  exact fun r hr ↦ ⟨hF r (mem_of_mem_erase hr),(mem_erase.mp hr).1.symm⟩

theorem support_exponents {F : Finset ℕ} (hF : ∀ p ∈ F, Nat.Prime p) (hc : F.card = 3) :
    ∃ a, SupportExponent F a ∧ ∀ p ∈ F, 0 ≤ a p ∧ a p ≤ 1/2 := by
  classical
  have h (p : ℕ) : ∃ b : ℝ, p ∈ F →
      (∃ N, Minima p (F.erase p) N ∧ Exponent p N b) ∧ 0 ≤ b ∧ b ≤ 1/2 := by
    by_cases hp : p ∈ F
    · obtain ⟨N,b,hm,he,hb⟩ := minima_exponent _ _ (reduced_system hF hc hp)
      exact ⟨b,fun _ ↦ ⟨⟨N,hm,he⟩,hb⟩⟩
    exact ⟨0,fun h ↦ (hp h).elim⟩
  choose a ha using h
  exact ⟨a,fun p hp ↦ (ha p hp).1,fun p hp ↦ (ha p hp).2⟩

theorem reduce_support (hs : Eligible F q n) (hd : p ∣ q) :
    Eligible (F.erase p) q n := by
  refine ⟨hs.1,?_,hs.2.2⟩
  intro r hr hrn
  refine mem_erase.mpr ⟨?_,hs.2.1 r hr hrn⟩
  rintro rfl
  exact hr.not_dvd_one (hs.2.2.coprime.gcd_eq_one ▸ Nat.dvd_gcd hrn hd)

theorem reduced_bound (hp : Nat.Prime p) {N : ℕ → ℕ} (hm : Minima p (F.erase p) N)
    {α : ℝ} (he : Exponent p N α) (ht : t < α) :
    ∀ᶠ q : ℕ in atTop, ∀ v : ℕ, 0 < v → q = p^v → ∀ n Q : ℕ,
      Eligible F q n → n ≤ Q^3 → (q:ℝ)^t ≤ log Q := by
  obtain ⟨b,hb,hb'⟩ := exists_between ht
  obtain ⟨m,hu⟩ := eventually_atTop.mp ((he.1 _ hb').and (gap hp hb 3))
  filter_upwards [eventually_gt_atTop (p^m)] with q hq
  rintro v hv rfl n Q hn hQ
  have h₁ : 1 < Q := by
    by_contra! h
    have := hn.1.trans_le (hQ.trans (Nat.pow_le_pow_left h 3))
    simp at this
  have h₂ : N v ≤ Q^3 := ((hm v).2 _ (reduce_support hn (dvd_pow_self _ hv.ne'))).trans hQ
  have h₃ := log_compare (hm v).1.1 h₁ (by decide : 0 < 3) h₂
  have h₄ : m ≤ v := le_of_not_gt fun h ↦ hq.not_ge (Nat.pow_le_pow_right hp.pos h.le)
  obtain ⟨h₅,h₆⟩ := hu v h₄
  have h₇ : 1 < (Q:ℝ) := by exact_mod_cast h₁
  have := hp.pos
  rw [Nat.cast_pow,← log_le_log_iff (by positivity) (log_pos h₇),log_rpow (by positivity),log_pow]
  norm_num at h₃ h₆
  linarith

theorem below_all (hF : ∀ p ∈ F, Nat.Prime p) (hc : F.card = 3)
    (ha : SupportExponent F a) (ht : 0 ≤ t) (ht' : t ≤ 1) (hu : ∀ p ∈ F, t < a p) :
    Admissible F t := by
  have hall : ∀ᶠ q : ℕ in atTop, ∀ p ∈ F, ∀ v : ℕ, 0 < v → q = p^v → ∀ n Q : ℕ,
      Eligible F q n → n ≤ Q^3 → (q:ℝ)^t ≤ log Q := by
    refine (eventually_all_finite F.finite_toSet).mpr fun p hp ↦ ?_
    obtain ⟨N,hm,he⟩ := ha p hp
    exact reduced_bound (hF p hp) hm he (hu p hp)
  refine ⟨ht,fun x hx ↦ ⟨min 1 (inSupportRate F),lt_min zero_lt_one (rate_positive hF),?_⟩⟩
  filter_upwards [hall,eventually_gt_atTop (⌊x⌋.natAbs+1)] with q hq hl
  intro Q hs
  have hq' : 1 < q := by omega
  obtain ⟨_,n,hn,hN⟩ := from_smooth hx hs hl
  by_cases h : q.primeFactors.card ≤ 1
  · obtain ⟨p,hp,v,hv,he⟩ := only_prime hq' hs.1 h
    exact (mul_le_of_le_one_left (by positivity) (min_le_left ..)).trans (hq p hp v hv he n Q hn hN)
  have hh : (q:ℝ)^t ≤ q := by
    simpa using Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hq'.le : (1:ℝ) ≤ q) ht'
  exact (mul_le_mul (min_le_right ..) hh (by positivity) (rate_positive hF).le).trans
    (linear_regime hF hx hs hl (by omega))

theorem admissible_zero (F : Finset ℕ) : Admissible F 0 := by
  refine ⟨le_rfl,fun x hx ↦ ⟨log 2, log_pos (by norm_num),?_⟩⟩
  filter_upwards [eventually_gt_atTop (⌊x⌋.natAbs+1)] with q hq
  intro Q h
  have hh := (from_smooth hx h hq).1
  rw [rpow_zero,mul_one]
  exact log_le_log (by norm_num) (by exact_mod_cast (show 2 ≤ Q by omega))

theorem optimal_three (F : Finset ℕ) (hF : ∀ p ∈ F, Nat.Prime p) (hc : F.card = 3)
    (hne : F.Nonempty) (a : ℕ → ℝ) (ha : SupportExponent F a) :
    IsLUB {t | Admissible F t} (F.inf' hne a) := by
  refine ⟨fun t ht ↦ (le_inf'_iff hne a).mpr fun p hp ↦ ?_,?_⟩
  · obtain ⟨N,hm,he⟩ := ha p hp
    exact upper_at ht (reduced_system hF hc hp) hp hm he
  intro c hc'
  have hc0 : 0 ≤ c := hc' (admissible_zero F)
  by_contra! h
  obtain ⟨t,ht,hg⟩ := exists_between h
  have hh (p : ℕ) (hp : p ∈ F) : t < a p := hg.trans_le (inf'_le _ hp)
  obtain ⟨p,hp⟩ := hne
  obtain ⟨N,hm,he⟩ := ha p hp
  have ht1 : t ≤ 1 := by linarith [hh p hp,half _ _ _ (reduced_system hF hc hp) hm _ he]
  exact ht.not_ge (hc' (below_all hF hc ha (hc0.trans ht.le) ht1 hh))

end SmoothConvergents

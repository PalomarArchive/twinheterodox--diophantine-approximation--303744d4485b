module

public import SmoothConvergents.SmoothIndex

@[expose] public section
noncomputable section
namespace SmoothConvergents
open Real Filter Finset

variable {F : Finset ℕ} {x t : ℝ} {p : ℕ}

theorem admissible_lower (h : Admissible F t) (hx : Irrational x) (hp : p.Prime) :
    ∃ C : ℝ, ∀ᶠ v : ℕ in atTop, ∀ Q, SmoothAt F x (p^v) Q →
      C + t*(v*log p) ≤ log (log Q) := by
  obtain ⟨c,hc,hh⟩ := h.2 x hx
  have ht : Tendsto (fun v : ℕ ↦ p^v) atTop atTop :=
    tendsto_atTop_mono (fun v ↦ Nat.le_of_lt
      (Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left hp.two_le v))) tendsto_id
  refine ⟨log c,?_⟩
  filter_upwards [ht.eventually hh] with v hv
  intro Q hQ
  have := hp.pos
  have hs := log_le_log (by positivity) (hv Q hQ)
  rw [Nat.cast_pow,log_mul hc.ne' (by positivity),log_rpow (by positivity),log_pow] at hs
  exact hs

theorem two_upper (hF : ∀ p ∈ F, Nat.Prime p) (hc : F.card = 2) (h : Admissible F t) :
    t ≤ 1 := by
  by_contra! ht
  obtain ⟨p,hp,r,hr,hd⟩ := one_lt_card_iff_nontrivial.mp (show 1 < F.card by omega)
  have hp' := hF p hp
  have hr' := hF r hr
  obtain ⟨G,hG,_,hh⟩ := one_prime p r hp' hr' hd
  obtain ⟨x,hx,hi⟩ := hG.exists_mem_open isOpen_Ioo (Set.nonempty_Ioo.mpr (by norm_num : (1:ℝ)<2))
  obtain ⟨hx',ha⟩ := hh x hx
  obtain ⟨C,hu⟩ := admissible_lower h hx' hp'
  have he := (((tendsto_natCast_atTop_atTop (R:=ℝ)).atTop_mul_const
    (log_prime hp')).const_mul_atTop (sub_pos.mpr ht)).eventually
      (eventually_gt_atTop (log (log r)-C))
  obtain ⟨m,hm⟩ := eventually_atTop.mp (hu.and he)
  obtain ⟨v,hv,P,Q,⟨_,_,hQ,⟨u,j,rfl,rfl⟩,_,hub⟩,ht'⟩ := ha hi m
  have hsm := to_smooth ((base_supported hp' hp).pow v) ((base_supported hr' hr).pow u)
    ((base_supported hr' hr).pow j) ht'
  obtain ⟨hl,he'⟩ := hm v hv
  have h₁ := hl _ hsm
  have h₂ : 1 < ((r^j:ℕ):ℝ) := by
    exact_mod_cast (show 1 < r^j from lt_of_le_of_lt (one_le_pow₀ hp'.pos) hQ)
  have h₃ := log_le_log (log_pos h₂) hub
  have := hp'.pos
  rw [log_mul (log_prime hr').ne' (by positivity),log_pow] at h₃
  change log (log r)-C < (t-1)*(v*log p) at he'
  linarith

theorem optimal_two (F : Finset ℕ) (hF : ∀ p ∈ F, Nat.Prime p) (hc : F.card = 2) :
    IsGreatest {t | Admissible F t} 1 :=
  ⟨two_lower hF hc,fun _ h ↦ two_upper hF hc h⟩

theorem upper_at (h : Admissible F t) (hp : SystemOfPrimes p (F.erase p))
    (hpF : p ∈ F) {N : ℕ → ℕ} (hm : Minima p (F.erase p) N)
    {α : ℝ} (he : Exponent p N α) : t ≤ α := by
  by_contra! ht
  obtain ⟨b,hb,hbt⟩ := exists_between ht
  obtain ⟨G,hG,_,hh⟩ := generic_successors _ _ _ _ hp hm he
  obtain ⟨x,hx,hi⟩ := hG.exists_mem_open isOpen_Ioo (Set.nonempty_Ioo.mpr (by norm_num : (1:ℝ)<2))
  obtain ⟨hx',ha⟩ := hh x hx
  obtain ⟨C,hu⟩ := admissible_lower h hx' hp.1
  have hg := (((tendsto_natCast_atTop_atTop (R:=ℝ)).atTop_mul_const
    (log_prime hp.1)).const_mul_atTop (sub_pos.mpr hbt)).eventually (eventually_gt_atTop (-C))
  obtain ⟨v,⟨Q,⟨P,hP,hQ,hxQ⟩,hsmall⟩,hl,hgap⟩ := ((ha hi b hb).and_eventually (hu.and hg)).exists
  have hf {n : ℕ} (hs : Supported (F.erase p) n) : Supported F n :=
    fun r hr hd ↦ mem_of_mem_erase (hs r hr hd)
  have hs := to_smooth ((base_supported hp.1 hpF).pow v) (hf hP) (hf hQ) hxQ
  change -C < (t-b)*(v*log p) at hgap
  linarith [hl Q hs]

end SmoothConvergents

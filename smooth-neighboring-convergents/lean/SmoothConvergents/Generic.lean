module

public import SmoothConvergents.LowerLimit
public import SmoothConvergents.Successor

@[expose] public section
noncomputable section
namespace SmoothConvergents
open Real Filter Set

open scoped Topology

def Occurs (p : ℕ) (F : Finset ℕ) (x : ℝ) (v Q : ℕ) : Prop :=
  ∃ P : ℕ, Supported F P ∧ Supported F Q ∧ Transition x P (p^v) Q

def NearSuccessor (p : ℕ) (F : Finset ℕ) (b : ℝ) (v P Q : ℕ) : Prop :=
  Supported F P ∧ Supported F Q ∧ log (log Q) < b*(v*log p)

theorem log_compare {n q k : ℕ} (hn : 1 < n) (hq : 1 < q) (hk : 0 < k)
    (h : n ≤ q^k) : log (log n) ≤ log k + log (log q) := by
  have hn' : 1 < (n:ℝ) := by exact_mod_cast hn
  have hq' : 1 < (q:ℝ) := by exact_mod_cast hq
  have hh := log_le_log (log_pos hn') (log_le_log (by linarith) (Nat.cast_le.mpr h))
  rwa [Nat.cast_pow,log_pow,log_mul (by positivity) (log_pos hq').ne'] at hh

theorem gap {b c : ℝ} {p : ℕ} (hp : p.Prime) (hb : c < b) (k : ℕ) :
    ∀ᶠ v : ℕ in atTop, log k < (b-c)*(v*log p) := by
  exact (((tendsto_natCast_atTop_atTop (R:=ℝ)).atTop_mul_const
    (log_prime hp)).const_mul_atTop (sub_pos.mpr hb)).eventually (eventually_gt_atTop _)

theorem successor_supply {p : ℕ} {F : Finset ℕ} {N : ℕ → ℕ} {α b : ℝ}
    (hp : SystemOfPrimes p F) (hm : Minima p F N) (he : Exponent p N α) (hb : α < b) :
    Supply p (NearSuccessor p F b) := by
  intro l h hl hlh hh m
  obtain ⟨c,hc,hb'⟩ := exists_between hb
  obtain ⟨K,hK,h⟩ := transfer F p hp l h hl.le hlh hh.le
  obtain ⟨v,⟨hv,hr⟩,hg,ht⟩ := (((he.2 _ hc).and_eventually h).and_eventually
    ((gap hp.1 hb' K).and (eventually_ge_atTop m))).exists
  obtain ⟨P,Q,hP,hQ,h₁,h₂,h₃,hs,hu⟩ := (hr _ (hm v)).1
  have hq : 1 < Q := lt_of_le_of_lt (one_le_pow₀ (show 1 ≤ p from hp.1.pos)) h₃
  rw [Nat.cast_pow] at h₁ h₂
  refine ⟨v,ht,P,Q,⟨hP,hQ,?_⟩,h₃,hs,h₁,h₂⟩
  linarith [log_compare hq (hm v).1.1 hK hu]

theorem generic_successors (p : ℕ) (F : Finset ℕ) (N : ℕ → ℕ) (α : ℝ)
    (hp : SystemOfPrimes p F) (hm : Minima p F N) (he : Exponent p N α) :
    ∃ G : Set ℝ, Dense G ∧ IsGδ G ∧ ∀ x ∈ G, Irrational x ∧
      (x ∈ Ioo (1:ℝ) 2 → ∀ b > α, ∃ᶠ v : ℕ in atTop,
        ∃ Q, Occurs p F x v Q ∧ log (log Q) < b*(v*log p)) := by
  let δ := fun i : ℕ ↦ 1/((i:ℝ)+1)
  have hh (i : ℕ) := realization p hp.1 (NearSuccessor p F (α+δ i))
    (successor_supply hp hm he (lt_add_of_pos_right _ (by unfold δ;positivity)))
  choose G hd hg hx using hh
  refine ⟨⋂ i, G i,dense_iInter_of_Gδ hg hd,IsGδ.iInter hg,?_⟩
  intro x h
  refine ⟨(hx 0 x (mem_iInter.mp h 0)).1,?_⟩
  intro hi b hb
  have ht : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨i,hi'⟩ := (ht.eventually (gt_mem_nhds (sub_pos.mpr hb))).exists
  have ha : α + δ i < b := by linarith
  refine frequently_atTop.mpr fun m ↦ ?_
  obtain ⟨v,hv,P,Q,⟨hP,hQ,hu⟩,hq⟩ := (hx i x (mem_iInter.mp h i)).2 hi m
  exact ⟨v,hv,Q,⟨P,hP,hQ,hq⟩,hu.trans_le (mul_le_mul_of_nonneg_right ha.le
    (mul_nonneg (Nat.cast_nonneg _) (log_prime hp.1).le))⟩


theorem transition_data {x : ℝ} {P q Q : ℕ} (hx : Irrational x) (ht : Transition x P q Q)
    (hq : 1 < q) : q < Q ∧ 0 < P ∧ P ≤ (⌊x⌋.natAbs+1)*q := by
  obtain ⟨n,hp,rfl,rfl⟩ := ht
  have H := (Rat.num_div_den _).trans hp
  have hd : ((x.convergent n).den:ℚ) ≠ 0 := by exact_mod_cast (x.convergent n).den_pos.ne'
  rw [div_left_inj₀ hd] at H
  have hnum : (x.convergent n).num = (P:ℤ) := by exact_mod_cast H
  refine ⟨next_larger hx n hq,?_,by simpa [hnum] using numerator_bound hx n⟩
  by_contra! he
  have he' : P = 0 := by omega
  rw [he',Nat.cast_zero,zero_div] at hp
  simp [hp] at hq

theorem min_cost {p : ℕ} {F : Finset ℕ} {N : ℕ → ℕ} {v Q : ℕ} {x : ℝ}
    (hp : p.Prime) (hm : Minima p F N) (hx : Irrational x)
    (h : Occurs p F x v Q) (hv : ⌊x⌋.natAbs+1 < v) :
    1 < Q ∧ N v ≤ Q^3 := by
  obtain ⟨P,hP,hQ,ht⟩ := h
  have hq : v < p^v := Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left hp.two_le v)
  obtain ⟨hlt,hn,hu⟩ := transition_data hx ht (by omega)
  have hpq : 1 < P*Q := lt_of_lt_of_le (by omega : 1 < Q) (Nat.le_mul_of_pos_left _ hn)
  refine ⟨by omega,le_trans ((hm v).2 _ ⟨hpq,hP.mul hQ,necessary hx ht⟩) ?_⟩
  rw [pow_succ Q 2,pow_two]
  exact Nat.mul_le_mul_right _ (hu.trans (Nat.mul_le_mul (by omega) hlt.le))

theorem pointwise_successors (p : ℕ) (F : Finset ℕ) (N : ℕ → ℕ) (α : ℝ)
    (hp : p.Prime) (hm : Minima p F N) (he : Exponent p N α) (x : ℝ) (hx : Irrational x) :
    ∀ b < α, ∀ᶠ v : ℕ in atTop, ∀ Q, Occurs p F x v Q → b*(v*log p) < log (log Q) := by
  intro b hb
  obtain ⟨c,hc,hc'⟩ := exists_between hb
  filter_upwards [he.1 c hc',gap hp hc 3,eventually_gt_atTop (⌊x⌋.natAbs+1)] with v hu hg hv
  intro Q h
  obtain ⟨hq,hQ⟩ := min_cost hp hm hx h hv
  linarith [log_compare (hm v).1.1 hq (by decide : 0 < 3) hQ]

end SmoothConvergents

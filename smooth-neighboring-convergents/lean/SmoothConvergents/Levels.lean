module

public import SmoothConvergents.Ample

@[expose] public section
noncomputable section
namespace SmoothConvergents
open Real Filter Finset


open scoped Topology

def NearLevels (p : ℕ) (F : Finset ℕ) (N : ℕ → ℕ) (α : ℝ) (f : ℕ → ℕ) :=
  StrictMono f ∧ (∀ i, Rich F (N (f i)) i) ∧
  Tendsto (fun i ↦ log (log (N (f i))) / (f i * log p)) atTop (𝓝 α)

theorem levels (p : ℕ) (F : Finset ℕ) (N : ℕ → ℕ) (hp : SystemOfPrimes p F)
    (hm : Minima p F N) (α : ℝ) (hα : 0 ≤ α) (ha : α < 1) (he : Exponent p N α) :
    ∃ f, NearLevels p F N α f ∧ ∀ i, (2*p^f i)^F.card < N (f i) := by
  let δ := fun i : ℕ ↦ 1/((i:ℝ)+1)
  have pick (i m : ℕ) : ∃ w > m, (2*p^w)^F.card < N w ∧ Rich F (N w) i ∧
      log (log (N w)) < (α+δ i)*(w*log p) := by
    have hi : α < α + δ i := by unfold δ; exact lt_add_of_pos_right _ (by positivity)
    obtain ⟨w,hw,hh,hg⟩ := frequently_atTop.mp (ample hp hm hα ha he (2*F.card) i hi) (m+1)
    have hpw : 2 ≤ p^w := hp.1.two_le.trans (Nat.le_self_pow (by omega) _)
    have hle : (2*p^w)^F.card ≤ p^(2*F.card*w) := by
      rw [mul_comm 2,show 2*F.card*w = w*2*F.card by ring,pow_mul,pow_mul,pow_two]
      exact Nat.pow_le_pow_left (Nat.mul_le_mul_left _ hpw) _
    exact ⟨w,by omega,hle.trans_lt hg,hh⟩
  choose g hg using pick
  let f : ℕ → ℕ := Nat.rec (g 0 0) (fun i w ↦ g (i+1) w)
  have hf : StrictMono f := strictMono_nat_of_lt_succ fun i ↦ (hg (i+1) (f i)).1
  have hw (i : ℕ) : (2*p^f i)^F.card < N (f i) ∧ Rich F (N (f i)) i ∧
      log (log (N (f i))) < (α+δ i)*(Nat.cast (R:=ℝ) (f i)*log p) := by
    cases i with
    | zero => exact (hg 0 0).2
    | succ i => exact (hg (i+1) (f i)).2
  refine ⟨f,⟨hf,fun i ↦ (hw i).2.1,?_⟩,fun i ↦ (hw i).1⟩
  have hx := log_prime hp.1
  refine tendsto_order.mpr ⟨?_,?_⟩
  · intro b hb
    filter_upwards [hf.tendsto_atTop.eventually (he.1 b hb),
      hf.tendsto_atTop.eventually (eventually_gt_atTop 0)] with i hi hi'
    exact (lt_div_iff₀ (by positivity)).mpr hi
  intro b hb
  have ht : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  filter_upwards [ht.eventually (gt_mem_nhds (sub_pos.mpr hb)),
    hf.tendsto_atTop.eventually (eventually_gt_atTop 0)] with i hi hi'
  apply lt_trans _ (show α + δ i < b by linarith)
  exact (div_lt_iff₀ (mul_pos (Nat.cast_pos.mpr hi') hx)).mpr (hw i).2.2

def Exact (F : Finset ℕ) (q n : ℕ) (l h : ℝ) :=
  ∃ P Q : ℕ, Supported F P ∧ Supported F Q ∧ l*q < P ∧ (P:ℝ) < h*q ∧
    q < Q ∧ Signed q (P*Q) 1 ∧ P*Q = n

theorem exact_pair (p : ℕ) (F : Finset ℕ) (N f : ℕ → ℕ) (α : ℝ)
    (hp : SystemOfPrimes p F) (hm : Minima p F N) (hbig : ∀ i, (2*p^f i)^F.card < N (f i))
    (hf : NearLevels p F N α f) (l h : ℝ) (hl : 1 ≤ l) (hlt : l < h) (hh : h ≤ 2) :
    ∀ᶠ i : ℕ in atTop, Exact F (p^f i) (N (f i)) l h := by
  have ht := hf.1.tendsto_atTop
  have hu := (tendsto_pow_atTop_atTop_of_one_lt
    (by exact_mod_cast hp.1.one_lt : 1 < (p:ℝ))).comp ht
  have hc : ∀ᶠ i : ℕ in atTop, ∀ r ∈ F, ∀ s ∈ F, r ≠ s →
      ∃ u w : ℕ, w ≤ i ∧ l*(p:ℝ)^f i < smooth r s u w ∧
        (smooth r s u w:ℝ) < h*(p:ℝ)^f i := by
    refine (eventually_all_finite F.finite_toSet).mpr fun r hr ↦ ?_
    refine (eventually_all_finite F.finite_toSet).mpr fun s hs ↦ ?_
    by_cases hn : r = s
    · exact Eventually.of_forall fun _ h ↦ (h hn).elim
    obtain ⟨M,hM⟩ := numerator r s (hp.2.2 r hr).1 (hp.2.2 s hs).1 hn l h (by linarith) hlt
    filter_upwards [hu.eventually hM,eventually_ge_atTop M] with i hi hi'
    obtain ⟨u,w,hw,hp'⟩ := hi
    exact fun _ ↦ ⟨u,w,hw.trans hi',hp'⟩
  filter_upwards [hc] with i hi
  have h1 := hbig i
  have h2 := lt_of_le_of_lt (Nat.pow_le_pow_right
    (by have := hp.1.pos;positivity : 0 < 2*p^f i) (show 2 ≤ F.card from hp.2.1)) h1
  obtain ⟨r,hr,s,hs,hn,a,ha,hmax,hpow⟩ := hf.2.1 i
  obtain ⟨u,w,hw,hP,hP'⟩ := hi r hr s hs hn
  obtain ⟨hr',_⟩ := hp.2.2 r hr
  obtain ⟨hs',_⟩ := hp.2.2 s hs
  let P := smooth r s u w
  have pp := hp.1.pos
  have hrp := hr'.pos
  have hsp := hs'.pos
  have hup : P < 2*p^f i := by
    exact_mod_cast hP'.trans_le (mul_le_mul_of_nonneg_right hh (by positivity))
  have hle : u ≤ a := by
    by_contra! hbad
    have h₃ : r^a ≤ 2*p^f i := (Nat.pow_le_pow_right hrp hbad.le).trans
      ((Nat.le_mul_of_pos_right _ (pow_pos hsp w)).trans hup.le)
    exact h1.not_ge (hmax.trans (Nat.pow_le_pow_left h₃ _))
  have hd : P ∣ N (f i) :=
    (((Nat.coprime_primes hr' hs').mpr hn).pow_left u |>.pow_right w).mul_dvd_of_dvd_of_dvd
      ((Nat.pow_dvd_pow _ hle).trans ha) ((Nat.pow_dvd_pow _ hw).trans hpow)
  have hx : P*p^f i < N (f i) := by
    rw [pow_two] at h2
    exact (Nat.mul_le_mul hup.le (by omega)).trans_lt h2
  obtain ⟨Q,hQ,ht',hs',_,he'⟩ := divisor _ _ _ _ _ (hm (f i)).1 hd
    (by unfold P smooth;positivity) hx le_rfl
  exact ⟨P,Q,((base_supported hr' hr).pow u).mul ((base_supported (hp.2.2 s hs).1 hs).pow w),
    hQ,by rw [Nat.cast_pow];exact hP,by rw [Nat.cast_pow];exact hP',ht',hs',he'⟩

end SmoothConvergents

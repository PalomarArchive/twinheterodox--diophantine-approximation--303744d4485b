module

public import SmoothConvergents.Levels

@[expose] public section
noncomputable section
namespace SmoothConvergents
open Real Filter Set


def Attained (F : Finset ℕ) (p : ℕ) (N f : ℕ → ℕ) (v P Q : ℕ) :=
  v ∈ Set.range f ∧ Supported F P ∧ Supported F Q ∧
    p^v < P ∧ P < 2*p^v ∧ p^v < Q ∧ P*Q = N v

theorem exact_minimum (p : ℕ) (F : Finset ℕ) (N : ℕ → ℕ) (hp : SystemOfPrimes p F)
    (hm : Minima p F N) (α : ℝ) (hα : 0 ≤ α) (ha : α < 1) (he : Exponent p N α) :
    ∃ f : ℕ → ℕ, NearLevels p F N α f ∧
      (∀ l h : ℝ, 1 ≤ l → l < h → h ≤ 2 →
        ∀ᶠ i : ℕ in atTop, Exact F (p^f i) (N (f i)) l h) ∧
      ∃ G : Set ℝ, Dense G ∧ IsGδ G ∧ ∀ x ∈ G, Irrational x ∧
        (x ∈ Ioo (1:ℝ) 2 → ∀ m : ℕ, ∃ v ≥ m, ∃ P Q : ℕ,
          Attained F p N f v P Q ∧ Transition x P (p^v) Q) := by
  obtain ⟨f,hf,hbig⟩ := levels p F N hp hm α hα ha he
  have h := exact_pair p F N f α hp hm hbig hf
  refine ⟨f,hf,h,realization p hp.1 (Attained F p N f) ?_⟩
  intro l u hl hlu hu m
  obtain ⟨i,hi,hv⟩ := ((h l u hl.le hlu hu.le).and
    (hf.1.tendsto_atTop.eventually (eventually_ge_atTop m))).exists
  obtain ⟨P,Q,hP,hQ,hP₁,hP₂,hQ',hs,hPQ⟩ := hi
  have hq : 0 < ((p^f i:ℕ):ℝ) := by exact_mod_cast pow_pos hp.1.pos (f i)
  have h₁ : p^f i < P := by exact_mod_cast (lt_mul_of_one_lt_left hq hl).trans hP₁
  have h₂ : P < 2*p^f i := by exact_mod_cast hP₂.trans (mul_lt_mul_of_pos_right hu hq)
  exact ⟨f i,hv,P,Q,⟨⟨i,rfl⟩,hP,hQ,h₁,h₂,hQ',hPQ⟩,hQ',hs,
    by rw [← Nat.cast_pow];exact hP₁,by rw [← Nat.cast_pow];exact hP₂⟩

/-- Lower and upper witnesses for the o(1) estimate for log Q.
Every positive error tolerance works eventually. -/
theorem endpoint (F : Finset ℕ) (q n : ℕ → ℕ) (hq : ∀ i, 0 < q i)
    (hm : ∀ i, Minimum F (q i) (n i))
    (hs : ∀ l h : ℝ, 1 ≤ l → l < h → h ≤ 2 →
      ∀ᶠ i : ℕ in atTop, Exact F (q i) (n i) l h)
    (l h : ℝ) (hl : 1 ≤ l) (hlt : l < h) (hh : h ≤ 2) (δ : ℝ) (hd : 0 < δ) :
    ∀ᶠ i : ℕ in atTop,
      (∀ P Q : ℕ, Supported F P → Supported F Q → q i < P →
        (P:ℝ) < h*q i → q i < Q → Signed (q i) (P*Q) 1 →
        log (n i) - log (h*q i) ≤ log Q) ∧
      (∃ P Q : ℕ, Supported F P ∧ Supported F Q ∧ l*q i < P ∧ (P:ℝ) < h*q i ∧
        q i < Q ∧ P*Q = n i ∧ log Q < log (n i) - log (h*q i) + δ) := by
  have hp : 0 < h := by linarith
  have hu : exp (-δ)*h < h := mul_lt_of_lt_one_left hp (exp_lt_one_iff.mpr (by linarith))
  filter_upwards [hs (max l (exp (-δ)*h)) h (hl.trans (le_max_left ..))
    (max_lt hlt hu) hh] with i hi
  have hqi := hq i
  have hpos : 0 < (q i:ℝ) := by positivity
  constructor
  · intro P Q hP hQ h₁ h₂ h₃ h₄
    have ht : 1 < P*Q := by nlinarith
    have hn := (hm i).2 _ ⟨ht,hP.mul hQ,h₄⟩
    have hg : 1 < (n i:ℝ) := by exact_mod_cast (hm i).1.1
    have hP' := hqi.trans h₁
    have hQ' := hqi.trans h₃
    have hz := log_le_log (by linarith : 0 < (n i:ℝ)) (Nat.cast_le.mpr hn)
    rw [Nat.cast_mul,log_mul (by positivity) (by positivity)] at hz
    linarith [log_lt_log (by positivity) h₂]
  obtain ⟨P,Q,hP,hQ,h₁,h₂,h₃,_,h₄⟩ := hi
  rw [max_mul_of_nonneg _ _ hpos.le] at h₁
  obtain ⟨hv,hw⟩ := max_lt_iff.mp h₁
  refine ⟨P,Q,hP,hQ,hv,h₂,h₃,h₄,?_⟩
  rw [mul_assoc] at hw
  have ht := log_lt_log (by positivity) hw
  rw [log_mul (by positivity) (by positivity),log_exp] at ht
  have hu' := lt_trans (by positivity) hw
  have := hqi.trans h₃
  rw [← h₄,Nat.cast_mul,log_mul hu'.ne' (by positivity)]
  linarith

end SmoothConvergents

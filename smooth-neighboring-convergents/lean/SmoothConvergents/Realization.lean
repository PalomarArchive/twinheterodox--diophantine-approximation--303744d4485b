module

public import SmoothConvergents.Three
public import SmoothConvergents.Example

@[expose] public section
noncomputable section
namespace SmoothConvergents
open Real Filter Set

theorem full_realization (p : ℕ) (F : Finset ℕ) (hp : SystemOfPrimes p F) :
    ∃ (N : ℕ → ℕ) (α : ℝ) (f : ℕ → ℕ), Minima p F N ∧ Exponent p N α ∧
      0 ≤ α ∧ α ≤ 1/2 ∧ NearLevels p F N α f ∧
      (∀ l h : ℝ, 1 ≤ l → l < h → h ≤ 2 →
        ∀ᶠ i : ℕ in atTop, Exact F (p^f i) (N (f i)) l h) ∧
      ∃ G : Set ℝ, Dense G ∧ IsGδ G ∧ ∀ x ∈ G, Irrational x ∧
        (x ∈ Ioo (1:ℝ) 2 → ∀ m : ℕ, ∃ v ≥ m, ∃ P Q : ℕ,
          Attained F p N f v P Q ∧ Transition x P (p^v) Q) := by
  obtain ⟨N,a,hN,he,ha,hb⟩ := minima_exponent p F hp
  obtain ⟨f,hf⟩ := exact_minimum p F N hp hN a ha (by linarith) he
  exact ⟨N,a,f,hN,he,ha,hb,hf⟩

theorem denominators_diverge (x : ℝ) (hx : Irrational x) :
    Tendsto (fun n : ℕ ↦ (x.convergent n).den) atTop atTop := by
  have h : StrictMono fun n : ℕ ↦ (x.convergent (n+1)).den := by
    apply strictMono_nat_of_lt_succ
    intro n
    obtain ⟨hy,ht⟩ := irrational_step hx
    obtain ⟨hd,_⟩ := prepend_pair ⌊x⌋ (positive_convergent hy ht n)
    obtain ⟨hd',_⟩ := prepend_pair ⌊x⌋ (positive_convergent hy ht (n+1))
    have he := (step_growth hy n).2 ht
    simp only [Real.convergent_succ x]
    omega
  exact (tendsto_add_atTop_iff_nat 1).mp h.tendsto_atTop

theorem three_linear (F : Finset ℕ) (hF : ∀ p ∈ F, Nat.Prime p) (hc : F.card = 3) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, Irrational x → ∀ᶠ q : ℕ in atTop,
      2 ≤ q.primeFactors.card → ∀ Q, SmoothAt F x q Q → C*q ≤ log Q := by
  refine ⟨_,rate_positive hF,fun x hx ↦ ?_⟩
  filter_upwards [eventually_gt_atTop (⌊x⌋.natAbs+1)] with q hq
  exact fun h Q hs ↦ linear_regime hF hx hs hq (by omega)

end SmoothConvergents

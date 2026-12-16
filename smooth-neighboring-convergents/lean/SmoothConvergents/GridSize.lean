module

public import SmoothConvergents.Stretch
public import SmoothConvergents.JetZero

@[expose] public section
noncomputable section
namespace SmoothConvergents.Fixed
open Finset Polynomial


variable {L W d R T h Δ p : ℕ} {ι : Type}

theorem Small.integral [Fact p.Prime] {x : ℚ} (hs : Small x T) : ValGe p 0 x := by
  obtain ⟨z,rfl,_⟩ := hs
  exact valGe_int_zero _

theorem Small.of_nat {n : ℕ} (h : n ≤ 2 ^ W) : Small (n:ℚ) W :=
  ⟨n,by simp,by rw [abs_of_nonneg (by positivity)]; exact_mod_cast h⟩

theorem Small.prod {α : Type} [Fintype α] {f : α → ℚ} {e : α → ℕ}
    (hf : ∀ i, Small (f i) (e i)) : Small (∏ i, f i) (∑ i, e i) := by
  classical
  unfold Small at hf
  choose z hz hb using hf
  refine ⟨∏ i, z i, by simp only [Int.cast_prod,hz], ?_⟩
  rw [abs_prod,← prod_pow_eq_pow_sum]
  exact prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun i _ => hb i)

theorem cell_size (i : Level L W) (s j : ℕ) (hj : j ≤ T) (ht : T ≤ W) :
    Small ((scale W:ℚ)^T * (hasseDeriv j (cell i)).eval (s:ℚ))
      ((s+2*W)*L + 10*W*T) := by
  have h0 := (Small.of_nat (scale_upper W)).pow (T-j)
  have h1 := h0.mul (basis_size s i.1.val i.2.val j i.2.isLt.le (hj.trans ht))
  rw [← mul_assoc,← pow_add,Nat.sub_add_cancel hj] at h1
  apply h1.mono
  have ha := Nat.mul_le_mul_left (s+2*W) (show i.1.val+1 ≤ L from i.1.isLt)
  rw [Nat.mul_sub]
  have := Nat.mul_le_mul_left (10*W) hj
  omega

def entry (r : ι → ℚ) (v : ι → Fin d → ℚ) (W T s j : ℕ) (τ : Fin d → ℕ)
    (i : ι × Level L W) :=
  ((scale W:ℚ)^T * (hasseDeriv j (cell i.2)).eval (s:ℚ)) * mon (v i.1) τ * r i.1 ^ s

def cost (L W d R T h : ℕ) := 4*h*(L+R+1) + (10+3*d)*W*T

variable {r : ι → ℚ} {v : ι → Fin d → ℚ}

theorem entry_size (hr : ∀ i, Small (r i) R) (hv : ∀ i k, Small (v i k) (3*W))
    (ht : T ≤ W) (hw : W ≤ h) {s j : ℕ} {τ : Fin d → ℕ}
    (hs : s < 2*h) (hj : j ≤ T) (hu : ∀ k, τ k ≤ T) (i : ι × Level L W) :
    Small (entry r v W T s j τ i) (cost L W d R T h) := by
  have hh : Small (mon (v i.1) τ) (d * (3*W*T)) := by
    have h0 := Small.prod (e:=fun _ => 3*W*T) (f:=fun k => v i.1 k ^ τ k)
      fun k => ((hv i.1 k).pow _).mono (Nat.mul_le_mul_left _ (hu k))
    simpa only [mon,sum_const,card_univ,Fintype.card_fin,smul_eq_mul] using h0
  apply (((cell_size i.2 s j hj ht).mul hh).mul ((hr i.1).pow s)).mono
  have h1 := Nat.mul_le_mul_right L (show s+2*W ≤ 4*h by omega)
  have h2 := Nat.mul_le_mul_left R (show s ≤ 4*h by omega)
  unfold cost
  nlinarith only [h1,h2,Nat.zero_le h]

theorem cost_bound (hw : W ≤ h) (hh : 1 ≤ h) (hd : 100*(L+R+1) ≤ Δ)
    (hb : 100*(10+3*d)*W*T ≤ h*Δ) :
    2*W+(1+2*W+cost L W d R T h)+cost L W d R T h < h*Δ/2 := by
  have hg := Nat.mul_le_mul_left h hd
  have hg' : 100*(h*(L+R+1)) ≤ h*Δ := by
    rw [← mul_assoc, mul_comm 100, mul_assoc];exact hg
  have h' : 100*((10+3*d)*W*T) ≤ h*Δ := by simpa only [mul_assoc] using hb
  have h0 := Nat.mul_le_mul_left h (show 1 ≤ L+R+1 by omega)
  unfold cost
  rw [mul_assoc 4]
  omega

end SmoothConvergents.Fixed

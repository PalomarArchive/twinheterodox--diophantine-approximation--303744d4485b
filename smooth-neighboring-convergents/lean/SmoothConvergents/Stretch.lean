module

public import SmoothConvergents.Extrapolate
public import SmoothConvergents.JetSize

@[expose] public section
noncomputable section
namespace SmoothConvergents.Fixed
open Finset Polynomial


variable {p W d Δ N H h T : ℕ}

theorem Small.vanish [Fact p.Prime] {x : ℚ} {E : ℕ} (hs : Small x E)
    (he : E < h*Δ/2) (hv : ValGe p ((h:ℤ)*Δ / 2) x) : x = 0 := by
  obtain ⟨z,rfl,hz⟩ := hs
  by_contra hn
  have hz' : z ≠ 0 := by exact_mod_cast hn
  have hd : (p:ℤ)^(h*Δ/2) ∣ z := dvd_int_of_valGe (by push_cast;exact hv)
  have hmin := Int.le_of_dvd (abs_pos.mpr hz') ((dvd_abs _ _).mpr hd)
  have hp : (2:ℤ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
  exact (not_lt.mpr (hmin.trans hz))
    ((pow_lt_pow_right₀ (by decide : (1:ℤ)<2) he).trans_le (by gcongr))

variable {ι : Type} [Fintype ι] {r : ι → ℚ} {v : ι → Fin d → ℚ} {P : ι → ℚ[X]}

/-- Propagate the zeros through H successive doublings. -/
theorem stretch [Fact p.Prime]
    (hj : Jets p P (H*Δ)) (hp : ∀ i, (P i).natDegree < N)
    (hz : Vanish r v P h (H*Δ))
    (hh : 8*(W+2) ≤ h) (hd : 0 < Δ) (hn : 16*N ≤ h*Δ)
    (hI : ∀ m, m ≤ (2^H*h)*Δ → ∃ a, Nonempty (Interpolation p m W r a v))
    (hs : ∀ h' ≥ h, ∀ s < 2*h', ∀ j ≤ H*Δ, ∀ τ : Fin d → ℕ, (∑ f, τ f) ≤ H*Δ →
      ∃ E < h'*Δ/2, Small (moment r v P s j τ) E) :
    Vanish r v P (2^H*h) 0 := by
  suffices hx : ∀ l ≤ H, Vanish r v P (2^l*h) ((H-l)*Δ) by simpa using hx H le_rfl
  intro l
  induction l with
  | zero => intro _;simpa using hz
  | succ l ih =>
    intro hl
    let b := 2^l*h
    have hb : h ≤ b := Nat.le_mul_of_pos_left _ (by positivity)
    have hu : b ≤ 2^H*h := Nat.mul_le_mul_right h (Nat.pow_le_pow_right (by decide) (by omega))
    have hn' := hn.trans (Nat.mul_le_mul_right Δ hb)
    have hlen : (H-(l+1))*Δ+Δ = (H-l)*Δ := by
      rw [← Nat.succ_mul, Nat.succ_eq_add_one, show H-(l+1)+1=H-l by omega]
    have hmax := Nat.mul_le_mul_right Δ (Nat.sub_le H l)
    let m := b*Δ-N
    have hm : N+m = b*Δ := by unfold m; omega
    obtain ⟨a,⟨I⟩⟩ := hI m ((Nat.sub_le ..).trans (Nat.mul_le_mul_right Δ hu))
    have hj' : Jets p P ((H-l)*Δ) := fun i s j h' => hj i s j (h'.trans hmax)
    intro s hs' j τ ht
    rw [pow_succ',mul_assoc] at hs'
    obtain ⟨E,hE,hsmall⟩ := hs b hb s hs' j (by omega) τ (by omega)
    exact hsmall.vanish hE (I.moment_bound hj' hp (ih (by omega)) (by omega)
      (hh.trans hb) hd hm hn' s)

end SmoothConvergents.Fixed

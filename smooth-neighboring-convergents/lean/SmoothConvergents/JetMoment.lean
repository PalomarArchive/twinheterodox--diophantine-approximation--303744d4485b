module

public import SmoothConvergents.JetExp

@[expose] public section
noncomputable section
namespace SmoothConvergents.Fixed
open Finset Polynomial


variable {p m W d : ℕ} {ι : Type} [Fintype ι]

def mon (v : Fin d → ℚ) (τ : Fin d → ℕ) : ℚ := ∏ j, v j ^ τ j

theorem mon_add (v : Fin d → ℚ) (τ σ : Fin d → ℕ) :
    mon v (fun j => τ j + σ j) = mon v τ * mon v σ := by
  simp only [mon,pow_add,prod_mul_distrib]

theorem mon_0 (v : Fin d → ℚ) : mon v (fun _ => 0) = 1 := by simp [mon]

theorem linear_power_zero (w : ι → ℚ) (v : ι → Fin d → ℚ) (q : Fin d → ℚ) (k : ℕ)
    (hz : ∀ σ : Fin d → ℕ, (∑ j, σ j) ≤ k → ∑ i, w i * mon (v i) σ = 0) :
    ∑ i, w i * (∑ j, v i j * q j)^k = 0 := by
  have h : ∀ σ : Fin d → ℕ, (∑ j, σ j) ≤ k →
      ∑ i, w i * ∏ j, (v i j * q j)^σ j = 0 := by
    intro σ hσ
    simp_rw [mul_pow,prod_mul_distrib,← mul_assoc,← sum_mul]
    rw [show (∑ i, w i * (∏ j, v i j ^ σ j)) = 0 from hz σ hσ,zero_mul]
  simpa using sum_pow_vanish_rat univ w (fun i j => v i j*q j) k h k (fun _ => 0) (by simp)

variable [Fact p.Prime]

theorem mon_integral {v : Fin d → ℚ} (hv : ∀ j, ValGe p 0 (v j)) (τ : Fin d → ℕ) :
    ValGe p 0 (mon v τ) := by
  simpa [mon] using valGe_prod (s := univ) (g := fun _ => 0) fun j _ => (hv j).pow0 (τ j)

/-- A rational logarithm satisfying one relation up to the truncation precision. -/
structure Interpolation (p m W : ℕ) (r a : ι → ℚ) (v : ι → Fin d → ℚ) where
  B : ℤ
  q : Fin d → ℚ
  ne : B ≠ 0
  loss : padicValInt p B ≤ W
  vint : ∀ i j, ValGe p 0 (v i j)
  rint : ∀ i, ValGe p 0 (r i)
  model : ∀ i, ModelsExp p m (a i) (r i)
  rel : ∀ i, ValGe p (2*(m:ℤ)) ((B:ℚ)*a i - ∑ j, v i j*q j)

variable {r a : ι → ℚ} {v : ι → Fin d → ℚ}

theorem Interpolation.clear (I : Interpolation p m W r a v) (w : ι → ℚ)
    (hw : ∀ i, ValGe p 0 (w i)) (k : ℕ)
    (hz : ∀ σ : Fin d → ℕ, (∑ j, σ j) ≤ k → ∑ i, w i * mon (v i) σ = 0) :
    ValGe p (2*(m:ℤ)-k*W-k) (∑ i, w i * (a i ^ k / k.factorial)) := by
  have h : ValGe p (2*(m:ℤ)) (∑ i, w i * ((I.B:ℚ) * a i)^k) := by
    rw [← sub_zero (∑ i, _),← linear_power_zero w v I.q k hz,← sum_sub_distrib]
    refine valGe_sum fun i _ => ?_
    rw [← mul_sub]
    have h1 := (valGe_int_zero I.B).mul0
      (valGe_mono (by decide : (0:ℤ) ≤ 3) (I.model i).1)
    have h2 := valGe_sub h1 (valGe_mono (by omega) (I.rel i))
    rw [sub_sub_cancel] at h2
    exact ((I.rel i).diffPow h1 h2 k).lmul0 (hw i)
  have h' := valGe_div_nat (Nat.factorial_ne_zero k)
    (valGe_div_int (pow_ne_zero k I.ne) h)
  have hu : (padicValInt p (I.B^k):ℤ) ≤ (k:ℤ)*W := by
    rw [← padicValRat.of_int,Int.cast_pow,padicValRat.pow,padicValRat.of_int]
    exact_mod_cast Nat.mul_le_mul_left k I.loss
  have hf := padicVal_factorial_le (p:=p) k
  refine valGe_mono (by omega) ?_ (k₂:=2*(m:ℤ)-padicValInt p (I.B^k)-multiplicity p k.factorial)
  convert h' using 1
  rw [sum_div,sum_div]
  refine sum_congr rfl fun i _ => ?_
  rw [Int.cast_pow,mul_pow]
  have hne : (I.B:ℚ) ≠ 0 := by exact_mod_cast I.ne
  field_simp


variable {P : ι → ℚ[X]} {s j T h : ℕ} {τ : Fin d → ℕ}

def wt (v : ι → Fin d → ℚ) (P : ι → ℚ[X]) (s j : ℕ) (τ : Fin d → ℕ) (i : ι) : ℚ :=
  (hasseDeriv j (P i)).eval (s:ℚ) * mon (v i) τ

def moment (r : ι → ℚ) (v : ι → Fin d → ℚ) (P : ι → ℚ[X]) (s j : ℕ)
    (τ : Fin d → ℕ) : ℚ := ∑ i, wt v P s j τ i * r i^s

def Vanish (r : ι → ℚ) (v : ι → Fin d → ℚ) (P : ι → ℚ[X]) (h T : ℕ) :=
  ∀ s : ℕ, s < h → ∀ (j : ℕ) (τ : Fin d → ℕ), j + ∑ f, τ f ≤ T → moment r v P s j τ = 0

def Jets (p : ℕ) (P : ι → ℚ[X]) (T : ℕ) :=
  ∀ i s j, j ≤ T → ValGe p 0 ((hasseDeriv j (P i)).eval (s:ℕ))

theorem Interpolation.approx (I : Interpolation p m W r a v) (hj : Jets p P T)
    (hs : s < h) (hz : Vanish r v P h T) {k : ℕ}
    (hb : j + (∑ f, τ f) + k ≤ T) :
    ValGe p (2*(m:ℤ) - k*W - 2*k)
      (∑ i, wt v P s j τ i * (hasseDeriv k (polyExp m (a i))).eval (s:ℚ)) := by
  have hw : ∀ i, ValGe p 0 (wt v P s j τ i) := fun i =>
    (hj i s j (by omega)).mul0 (mon_integral (I.vint i) τ)
  have hmain := I.clear (fun i => wt v P s j τ i * r i^s)
    (fun i => (hw i).mul0 ((I.rint i).pow0 s)) k (by
      intro σ hσ
      have hh := hz s hs j (fun f => τ f + σ f) (by rw [sum_add_distrib]; omega)
      rw [← hh]
      unfold moment wt
      refine sum_congr rfl fun i _ => ?_
      rw [mon_add]; ring)
  have he : ValGe p (2*((m:ℤ) - k)) ((∑ i, wt v P s j τ i *
        (hasseDeriv k (polyExp m (a i))).eval (s:ℚ)) -
      ∑ i, wt v P s j τ i * r i ^ s * (a i ^ k / k.factorial)) := by
    rw [← sum_sub_distrib]
    refine valGe_sum fun i _ => ?_
    rw [mul_assoc, mul_comm (r i^s),← mul_sub]
    exact ((I.model i).jet k s).lmul0 (hw i)
  have hpos : (0:ℤ) ≤ k*W := by positivity
  have ht := valGe_add (valGe_mono (k₁:=2*(m:ℤ) - k*W - 2*k) (by omega) he)
    (valGe_mono (by omega) hmain)
  rw [sub_add_cancel] at ht
  exact ht

end SmoothConvergents.Fixed

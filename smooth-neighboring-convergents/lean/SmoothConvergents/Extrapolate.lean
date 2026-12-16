module

public import SmoothConvergents.JetMoment

@[expose] public section
noncomputable section
namespace SmoothConvergents.Fixed
open Finset Polynomial


variable {ι : Type} [Fintype ι] {p m W d h j t T N Δ : ℕ}
    {r a : ι → ℚ} {v : ι → Fin d → ℚ} {P : ι → ℚ[X]} {τ : Fin d → ℕ}

def auxPoly (m : ℕ) (a : ι → ℚ) (v : ι → Fin d → ℚ) (P : ι → ℚ[X])
    (j : ℕ) (τ : Fin d → ℕ) : ℚ[X] :=
  ∑ i, mon (v i) τ • (hasseDeriv j (P i) * polyExp m (a i))

theorem aux_degree (hm : 0 < m) (hp : ∀ i, (P i).natDegree < N) :
    (auxPoly m a v P j τ).natDegree < N + m := by
  have hle : (auxPoly m a v P j τ).natDegree ≤ N + m - 1 := by
    refine natDegree_sum_le_of_forall_le _ _ fun i _ => ?_
    rw [smul_eq_C_mul]
    refine (natDegree_C_mul_le ..).trans (natDegree_mul_le.trans ?_)
    have := natDegree_hasseDeriv_le (P i) j
    have := degree_polyExp hm (a i)
    have := hp i
    omega
  omega

theorem aux_jet (m t s j : ℕ) (a : ι → ℚ) (v : ι → Fin d → ℚ)
    (P : ι → ℚ[X]) (τ : Fin d → ℕ) :
    (hasseDeriv t (auxPoly m a v P j τ)).eval (s:ℚ) =
    ∑ z ∈ antidiagonal t, (((z.1+j).choose z.1:ℕ):ℚ) *
      ∑ i, wt v P s (z.1+j) τ i * (hasseDeriv z.2 (polyExp m (a i))).eval (s:ℚ) := by
  simp only [auxPoly,map_sum,map_smul,hasseDeriv_mul,eval_finset_sum,eval_smul,smul_eq_mul,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun z _ => sum_congr rfl fun i _ => ?_
  rw [eval_mul,← LinearMap.comp_apply,hasseDeriv_comp,LinearMap.smul_apply,eval_smul,
    nsmul_eq_mul]
  unfold wt
  ring

variable [Fact p.Prime]

theorem Interpolation.taylor (I : Interpolation p m W r a v) (hj : Jets p P T)
    {s : ℕ} (hs : s < h) (hz : Vanish r v P h T) (ht : t < Δ)
    (hb : j + (∑ f, τ f) + Δ ≤ T) :
    ValGe p (2*(m:ℤ) - Δ*W - 2*Δ)
      (((auxPoly m a v P j τ).comp (X + C (s:ℚ))).coeff t) := by
  rw [← taylor_apply,taylor_coeff,aux_jet]
  refine valGe_sum fun z hmem => ?_
  have := mem_antidiagonal.mp hmem
  have hle : (z.2:ℤ)*W ≤ (Δ:ℤ)*W := by
    exact_mod_cast Nat.mul_le_mul_right W (show z.2 ≤ Δ by omega)
  exact (valGe_mono (by omega) (I.approx hj hs hz (j:=z.1+j) (k:=z.2) (τ:=τ)
    (by omega))).lmul0 (valGe_nat_zero _)


theorem Interpolation.moment_bound (I : Interpolation p m W r a v)
    (hj : Jets p P T) (hp : ∀ i, (P i).natDegree < N)
    (hz : Vanish r v P h T) (hb : j + (∑ f, τ f) + Δ ≤ T)
    (hh : 8*(W+2) ≤ h) (hΔ : 0 < Δ) (hm : N + m = h*Δ)
    (hn : 16*N ≤ h*Δ) (s : ℕ) :
    ValGe p ((h:ℤ)*Δ / 2) (moment r v P s j τ) := by
  have hh' : 16 ≤ h := by omega
  have h0 : 0 < h * Δ := Nat.mul_pos (by omega) hΔ
  have hm' : 0 < m := by omega
  have hd : (auxPoly m a v P j τ).natDegree < h*Δ := hm ▸ aux_degree hm' hp
  have he := padic_hermite_poly_valGe (by omega : 1 ≤ h) hΔ
    (P := auxPoly m a v P j τ) (fun _ ht => coeff_eq_zero_of_natDegree_lt (hd.trans_le ht))
    (fun i _ ht => I.taylor hj i.isLt hz ht hb) (s:ℤ)
  rw [Int.cast_natCast] at he
  have h1 := Nat.mul_le_mul_left Δ (four_mul_log_le (Fact.out : p.Prime).two_le hh')
  have h2 := Nat.mul_le_mul_left Δ hh
  rw [Nat.mul_comm h Δ] at hm hn h0
  have h3 : 4*(Δ * Nat.log p h) ≤ Δ*h := by simpa [mul_left_comm] using h1
  have h4 : 8*(Δ * W + 2*Δ) ≤ Δ*h := by
    rw [mul_comm 2,← mul_add, mul_left_comm]
    exact h2
  have h5 : (h:ℤ)*Δ / 2 ≤ 2*(m:ℤ) - Δ*W - 2*Δ - Δ*h - Δ*(Nat.log p h:ℤ) := by
    rw [mul_comm (h:ℤ)]
    omega
  have h6 : (h:ℤ)*Δ / 2 ≤ 2*(m:ℤ) := by rw [mul_comm (h:ℤ)]; omega
  have h7 : ValGe p (2*(m:ℤ))
      ((auxPoly m a v P j τ).eval (s:ℚ) - moment r v P s j τ) := by
    rw [auxPoly,eval_finset_sum,moment,← sum_sub_distrib]
    refine valGe_sum fun i _ => ?_
    rw [eval_smul,smul_eq_mul,eval_mul,eval_polyExp,wt,mul_left_comm,← mul_assoc,← mul_sub]
    exact ((I.model i).2 s).lmul0 ((hj i s _ (by omega)).mul0 (mon_integral (I.vint i) τ))
  have hh7 := valGe_sub (valGe_mono h5 he) (valGe_mono h6 h7)
  rw [sub_sub_cancel] at hh7
  exact hh7

end SmoothConvergents.Fixed

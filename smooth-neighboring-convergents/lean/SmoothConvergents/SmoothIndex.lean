module

public import SmoothConvergents.Generic
public import SmoothConvergents.Split

@[expose] public section
noncomputable section
namespace SmoothConvergents
open Real Filter Finset

def SmoothAt (F : Finset ℕ) (x : ℝ) (q Q : ℕ) :=
  Supported F q ∧ Supported F Q ∧ ∃ n : ℕ,
    (x.convergent n).den = q ∧ (x.convergent (n+1)).den = Q ∧
    Supported F (x.convergent n).num.natAbs

def Admissible (F : Finset ℕ) (t : ℝ) :=
  0 ≤ t ∧ ∀ x : ℝ, Irrational x → ∃ C : ℝ, 0 < C ∧
    ∀ᶠ q : ℕ in atTop, ∀ Q : ℕ, SmoothAt F x q Q → C*(q:ℝ)^t ≤ log Q

def inSupportRate (F : Finset ℕ) : ℝ := log 2 / (6*priceFactor F)

variable {F : Finset ℕ} {x : ℝ} {q Q P n p : ℕ}

theorem to_smooth (hq : Supported F q) (hP : Supported F P) (hQ : Supported F Q)
    (h : Transition x P q Q) : SmoothAt F x q Q := by
  obtain ⟨n,hp,rfl,rfl⟩ := h
  have H := (Rat.num_div_den _).trans hp
  have hd : ((x.convergent n).den:ℚ) ≠ 0 := by exact_mod_cast (x.convergent n).den_pos.ne'
  rw [div_left_inj₀ hd] at H
  have hnum : (x.convergent n).num = (P:ℤ) := by exact_mod_cast H
  exact ⟨hq,hQ,n,rfl,rfl,by simpa [hnum] using hP⟩

theorem from_smooth (hx : Irrational x) (h : SmoothAt F x q Q)
    (hl : ⌊x⌋.natAbs+1 < q) : q < Q ∧ ∃ n, Eligible F q n ∧ n ≤ Q^3 := by
  have hq : 1 < q := by omega
  obtain ⟨_,hQ,m,rfl,rfl,hP⟩ := h
  have hnext := next_larger hx m hq
  have hs := successor_signed hx m
  have hn : 0 < (x.convergent m).num.natAbs := by
    by_contra! hz
    have hcop := hs.coprime
    rw [show (x.convergent m).num.natAbs = 0 by omega,zero_mul,Nat.coprime_zero_left] at hcop
    omega
  refine ⟨hnext,_,⟨lt_of_lt_of_le (hq.trans hnext) (Nat.le_mul_of_pos_left _ hn),
    hP.mul hQ,hs⟩,?_⟩
  rw [pow_succ _ 2,pow_two]
  exact Nat.mul_le_mul_right _ ((numerator_bound hx m).trans
    (Nat.mul_le_mul (hl.trans hnext).le hnext.le))

theorem rate_positive (hF : ∀ p ∈ F, Nat.Prime p) : 0 < inSupportRate F :=
  div_pos (log_pos (by norm_num)) (by have := priceFactor_pos hF;positivity)

theorem singleton_rate (hF : ∀ p ∈ F, Nat.Prime p) (hq : Supported F q)
    (hn : Eligible F q n) (hc : n.primeFactors.card ≤ 1) (h : n ≤ Q^3) :
    inSupportRate F * q ≤ log Q := by
  obtain ⟨r,hr,m,hm,rfl⟩ := only_prime hn.1 hn.2.1 hc
  have hp := priceFactor_pos hF
  have hi : (q:ℝ) ≤ (priceFactor F:ℝ) * (2*m) := by
    exact_mod_cast Nat.le_of_dvd (by positivity) (powers_dvd hF hq hr m hm hn.2.2)
  have hh : 0 < ((r^m:ℕ):ℝ) := Nat.cast_pos.mpr (by have := hn.1;omega)
  have hh' := log_le_log hh (Nat.cast_le.mpr h)
  rw [Nat.cast_pow,Nat.cast_pow,log_pow,log_pow] at hh'
  have h₂ : log 2 ≤ log r := log_le_log (by norm_num) (by exact_mod_cast (hF r hr).two_le)
  have hw : (m:ℝ)*log 2 ≤ 3*log Q := by
    norm_num at hh'
    exact (mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg _)).trans hh'
  unfold inSupportRate
  have h₀ : 0 < log 2 := log_pos (by norm_num)
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right hi h₀.le, mul_le_mul_of_nonneg_left hw
    (Nat.cast_nonneg (α:=ℝ) (priceFactor F))]

theorem linear_regime (hF : ∀ p ∈ F, Nat.Prime p) (hx : Irrational x) (h : SmoothAt F x q Q)
    (hl : ⌊x⌋.natAbs+1 < q) (hc : F.card ≤ q.primeFactors.card + 1) :
    inSupportRate F * q ≤ log Q := by
  obtain ⟨_,n,hn,hu⟩ := from_smooth hx h hl
  have := support_count hn h.1
  exact singleton_rate hF h.1 hn (by omega) hu

theorem two_lower (hF : ∀ p ∈ F, Nat.Prime p) (hc : F.card = 2) :
    Admissible F 1 := by
  refine ⟨zero_le_one,fun x hx ↦ ⟨_,rate_positive hF,?_⟩⟩
  filter_upwards [eventually_gt_atTop (⌊x⌋.natAbs+1)] with q hq
  intro Q h
  rw [rpow_one]
  have := factors_pos (show 1 < q by omega)
  exact linear_regime hF hx h hq (by omega)

end SmoothConvergents

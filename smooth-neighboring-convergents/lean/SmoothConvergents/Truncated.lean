/-
Adapted for Lean 4.36.0 from ABC-RESEARCH, commit 03dcf73fd5936451454d073fc4ab91b88cb5f590.
https://github.com/Miyamoto-Renya/ABC-RESEARCH
AbcResearch/Baker/PadicNLogBaker.lean and AbcResearch/Core/BesicovitchAndHermite.lean
Apache License 2.0. Changes include the selected lemmas, namespaces, imports and proofs.
-/
module

public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.NumberTheory.Fermat
public import Mathlib.Algebra.Polynomial.Taylor
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.LinearCombination

@[expose] public section
noncomputable section
namespace SmoothConvergents.Fixed
open Polynomial

set_option maxHeartbeats 2200000

lemma finset_sum_coeff {ι : Type*} (s : Finset ι) (f : ι → ℚ[X]) (n : ℕ) :
    (∑ i ∈ s, f i).coeff n = ∑ i ∈ s, (f i).coeff n := by
  simp

lemma eval_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℚ[X]) (x : ℚ) :
    (∑ i ∈ s, f i).eval x = ∑ i ∈ s, (f i).eval x :=
  map_sum (Polynomial.evalRingHom x) f s

lemma eval_finset_prod {ι : Type*} (s : Finset ι) (f : ι → ℚ[X]) (x : ℚ) :
    (∏ i ∈ s, f i).eval x = ∏ i ∈ s, (f i).eval x :=
  map_prod (Polynomial.evalRingHom x) f s

lemma mult_le_of_dvd {p a b : ℕ} [Fact p.Prime] (hb : b ≠ 0) (hab : a ∣ b) :
    multiplicity p a ≤ multiplicity p b :=
  (multiplicity_dvd_iff_le hb).mp (dvd_trans (pow_multiplicity_dvd p a) hab)

lemma mult_eq_zero_of_not_dvd {p a : ℕ} [Fact p.Prime] (h : ¬ p ∣ a) :
    multiplicity p a = 0 := by
  by_contra hne
  exact h (dvd_of_one_le_multiplicity (Nat.pos_of_ne_zero hne))

lemma prime_dvd_finset_prod_iff {ι : Type*} {p : ℕ} (hp : p.Prime)
    (s : Finset ι) (f : ι → ℕ) :
    p ∣ (∏ i ∈ s, f i) ↔ ∃ i ∈ s, p ∣ f i := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Finset.notMem_empty, false_and, exists_false, iff_false]
    exact hp.not_dvd_one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, hp.dvd_mul, ih]
    simp only [Finset.mem_insert, exists_eq_or_imp]

/-! ## 1. 순수 유리수 $p$-진 평가 술어 (`ValGe`) 및 기본 보조정리 -/

/-- `x : ℚ`의 $p$-진 평가가 `k : ℤ` 이상임을 나타내는 0-안전 술어 (`x = 0`을 별도 분기 없이 흡수!). -/
def ValGe (p : ℕ) (k : ℤ) (x : ℚ) : Prop :=
  x = 0 ∨ k ≤ padicValRat p x

lemma valGe_zero (p : ℕ) (k : ℤ) : ValGe p k 0 := Or.inl rfl

lemma valGe_mono {p : ℕ} {k₁ k₂ : ℤ} {x : ℚ} (h : k₁ ≤ k₂) (hx : ValGe p k₂ x) :
    ValGe p k₁ x := by
  rcases hx with rfl | hx
  · exact Or.inl rfl
  · exact Or.inr (le_trans h hx)

lemma valGe_neg {p : ℕ} {k : ℤ} {x : ℚ} (hx : ValGe p k x) : ValGe p k (-x) := by
  rcases hx with rfl | hx
  · exact Or.inl (by simp)
  · by_cases h0 : x = 0
    · exact Or.inl (by simp [h0])
    · right; rwa [padicValRat.neg]

lemma valGe_add {p : ℕ} [Fact p.Prime] {k : ℤ} {x y : ℚ}
    (hx : ValGe p k x) (hy : ValGe p k y) : ValGe p k (x + y) := by
  by_cases hxy : x + y = 0
  · exact Or.inl hxy
  · rcases hx with rfl | hx
    · simpa using hy
    · rcases hy with rfl | hy
      · rw [add_zero]; exact Or.inr hx
      · right
        have hmin : min (padicValRat p x) (padicValRat p y) ≤ padicValRat p (x + y) :=
          padicValRat.min_le_padicValRat_add hxy
        exact le_trans (le_min hx hy) hmin

lemma valGe_sub {p : ℕ} [Fact p.Prime] {k : ℤ} {x y : ℚ}
    (hx : ValGe p k x) (hy : ValGe p k y) : ValGe p k (x - y) := by
  rw [sub_eq_add_neg]; exact valGe_add hx (valGe_neg hy)

lemma valGe_sum {p : ℕ} [Fact p.Prime] {ι : Type*} {s : Finset ι} {f : ι → ℚ} {k : ℤ}
    (hf : ∀ i ∈ s, ValGe p k (f i)) : ValGe p k (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [valGe_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact valGe_add (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma valGe_mul {p : ℕ} [Fact p.Prime] {k₁ k₂ : ℤ} {x y : ℚ}
    (hx : ValGe p k₁ x) (hy : ValGe p k₂ y) : ValGe p (k₁ + k₂) (x * y) := by
  by_cases h0 : x = 0
  · subst h0; simp [valGe_zero]
  by_cases h1 : y = 0
  · subst h1; simp [valGe_zero]
  rcases hx with rfl | hx
  · exact absurd rfl h0
  rcases hy with rfl | hy
  · exact absurd rfl h1
  right
  rw [padicValRat.mul h0 h1]
  omega

lemma valGe_pow {p : ℕ} [Fact p.Prime] {k : ℤ} {x : ℚ} (hx : ValGe p k x) :
    ∀ m : ℕ, ValGe p ((m : ℤ) * k) (x ^ m)
  | 0 => by
    simp only [Nat.cast_zero, zero_mul, pow_zero]
    right; simp [padicValRat.one]
  | m + 1 => by
    rw [pow_succ, show ((m + 1 : ℕ) : ℤ) * k = (m : ℤ) * k + k by push_cast; ring]
    exact valGe_mul (valGe_pow hx m) hx

lemma valGe_prod {p : ℕ} [Fact p.Prime] {ι : Type*} {s : Finset ι} {f : ι → ℚ} {g : ι → ℤ}
    (hf : ∀ i ∈ s, ValGe p (g i) (f i)) :
    ValGe p (∑ i ∈ s, g i) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp; right; simp [padicValRat.one]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact valGe_mul (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma valGe_int_zero {p : ℕ} [Fact p.Prime] (a : ℤ) : ValGe p 0 (a : ℚ) := by
  by_cases h0 : a = 0
  · subst h0; simp [valGe_zero]
  · right
    rw [padicValRat.of_int]
    exact Nat.cast_nonneg _

lemma valGe_nat_zero {p : ℕ} [Fact p.Prime] (n : ℕ) : ValGe p 0 (n : ℚ) := by
  simpa using valGe_int_zero (p := p) (n : ℤ)

lemma valGe_int_of_dvd {p : ℕ} [Fact p.Prime] {a : ℤ} {k : ℕ} (h : (p : ℤ) ^ k ∣ a) :
    ValGe p (k : ℤ) (a : ℚ) := by
  rcases h with ⟨c, rfl⟩
  push_cast
  have hp : ValGe p 1 (p : ℚ) := by
    right; rw [padicValRat.self (Fact.out : p.Prime).one_lt]
  have hpk := valGe_pow hp k
  simp only [mul_one] at hpk
  have hc := valGe_int_zero (p := p) c
  simpa using valGe_mul hpk hc

lemma dvd_int_of_valGe {p : ℕ} [Fact p.Prime] {a : ℤ} {k : ℕ}
    (h : ValGe p (k : ℤ) (a : ℚ)) : (p : ℤ) ^ k ∣ a := by
  by_cases ha : a = 0
  · subst ha; exact dvd_zero _
  · rcases h with h0 | hle
    · exact absurd (Int.cast_eq_zero.mp h0) ha
    · rw [padicValRat.of_int] at hle
      have hnat : k ≤ padicValInt p a := by exact_mod_cast hle
      exact (padicValInt_dvd_iff k a).mpr (Or.inr hnat)

lemma valGe_div_nat {p : ℕ} [Fact p.Prime] {x : ℚ} {k : ℤ} {m : ℕ}
    (hm : m ≠ 0) (hx : ValGe p k x) :
    ValGe p (k - (multiplicity p m : ℤ)) (x / (m : ℚ)) := by
  by_cases h0 : x = 0
  · subst h0; simp [valGe_zero]
  · rcases hx with rfl | hx
    · exact absurd rfl h0
    · right
      have hm_q : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hm
      rw [padicValRat.div h0 hm_q, padicValRat.of_nat]
      omega

lemma valGe_div_int {p : ℕ} [Fact p.Prime] {x : ℚ} {k : ℤ} {m : ℤ}
    (hm : m ≠ 0) (hx : ValGe p k x) :
    ValGe p (k - (padicValInt p m : ℤ)) (x / (m : ℚ)) := by
  by_cases h0 : x = 0
  · subst h0; simp [valGe_zero]
  · rcases hx with rfl | hx
    · exact absurd rfl h0
    · right
      have hm_q : (m : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hm
      rw [padicValRat.div h0 hm_q, padicValRat.of_int]
      omega

lemma valGe_inv_of_not_dvd_int {p : ℕ} [Fact p.Prime] {m : ℤ}
    (hm : ¬ (p : ℤ) ∣ m) : ValGe p 0 ((m : ℚ)⁻¹) := by
  have hm0 : m ≠ 0 := fun h => hm (h ▸ dvd_zero _)
  have hv0 : padicValInt p m = 0 := by
    rw [padicValInt]
    apply mult_eq_zero_of_not_dvd
    intro hd
    exact hm (Int.dvd_natAbs.mp (by exact_mod_cast hd))
  have h1 := valGe_div_int (p := p) hm0 (valGe_nat_zero (p := p) 1)
  simp only [hv0, Nat.cast_zero, sub_zero, Nat.cast_one, one_div] at h1
  exact h1

/-- 모든 소수 $p \ge 2$와 모든 $k \ge 1$에 대해 `multiplicity p k ≤ k - 1`. -/
lemma multiplicity_le_pred {p : ℕ} [Fact p.Prime] {k : ℕ} (hk : 1 ≤ k) :
    multiplicity p k ≤ k - 1 := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hpow_le : p ^ multiplicity p k ≤ k :=
    Nat.le_of_dvd hk (pow_multiplicity_dvd p k)
  have h2pow : 2 ^ multiplicity p k ≤ p ^ multiplicity p k :=
    Nat.pow_le_pow_left hp2 _
  have hlt : multiplicity p k < 2 ^ multiplicity p k := Nat.lt_two_pow_self
  omega

/-- 모든 소수 $p \ge 2$와 모든 $n \in \mathbb{N}$에 대해 `multiplicity p n! ≤ n`
(귀납법: `multiplicity p n! = ∑_{i=1}^{b-1} n / p^i` 보다 훨씬 간단한 5줄 귀납 증명!). -/
lemma padicVal_factorial_le {p : ℕ} [Fact p.Prime] (n : ℕ) :
    multiplicity p n.factorial ≤ n :=
  _root_.multiplicity_factorial_le p n

/-- `h ≥ 16`과 모든 소수 `p ≥ 2`에 대해 `4 * Nat.log p h ≤ h`. -/
lemma four_mul_log_le {p h : ℕ} (hp : 2 ≤ p) (hh : 16 ≤ h) :
    4 * Nat.log p h ≤ h := by
  set k := Nat.log p h
  by_cases hk : k ≤ 3
  · omega
  · have hk4 : 4 ≤ k := by omega
    have hpow : p ^ k ≤ h := Nat.pow_log_le_self p (by omega)
    have h2pow : 2 ^ k ≤ p ^ k := Nat.pow_le_pow_left hp k
    have h4k : ∀ m : ℕ, 4 ≤ m → 4 * m ≤ 2 ^ m := by
      intro m hm
      induction m with
      | zero => omega
      | succ m ih =>
        by_cases h4 : m = 3
        · subst h4; norm_num
        · have hm4 : 4 ≤ m := by omega
          have := ih hm4
          rw [pow_succ]; omega
    exact le_trans (h4k k hk4) (le_trans h2pow hpow)

/-- 균일 지수 `padicExp p`: 모든 소수 `p ≥ 2`와 `p ∤ q`에 대해 `p^3 ∣ q^(padicExp p) - 1`! -/
def padicExp (p : ℕ) : ℕ :=
  if p = 2 then 4 else p * p * (p - 1)

lemma padicExp_pos {p : ℕ} (hp : p.Prime) : 1 ≤ padicExp p := by
  unfold padicExp
  split_ifs with h2
  · omega
  · have := hp.two_le
    have h1 : 1 ≤ p * p := Nat.mul_pos hp.pos hp.pos
    have h2' : 1 ≤ p - 1 := by omega
    exact Nat.mul_pos h1 h2'

lemma padicExp_le_cube {p : ℕ} (hp : p.Prime) : padicExp p ≤ p ^ 3 := by
  unfold padicExp
  split_ifs with h2
  · subst h2; norm_num
  · have := hp.two_le
    calc p * p * (p - 1) ≤ p * p * p := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
      _ = p ^ 3 := by ring

/-- 핵심 합동식: 임의의 소수 `p ≥ 2`와 `¬ p ∣ q`에 대해 `(p : ℤ) ^ 3 ∣ (q : ℤ) ^ (padicExp p) - 1`! -/
lemma pow_padicExp_sub_one_dvd {p q : ℕ} (hp : p.Prime) (hq : ¬ p ∣ q) :
    ((p : ℤ) ^ 3) ∣ ((q : ℤ) ^ (padicExp p) - 1) := by
  have hcop : Nat.Coprime q p := (hp.coprime_iff_not_dvd.mpr hq).symm
  unfold padicExp
  split_ifs with h2
  · subst h2
    -- q 는 홀수 ⇒ q = 2k + 1 ⇒ q^4 - 1 = (q-1)(q+1)(q^2+1) 은 16의 배수 (8의 배수)!
    have hodd : q % 2 = 1 := by
      rcases Nat.mod_two_eq_zero_or_one q with h0 | h1
      · exact absurd (Nat.dvd_of_mod_eq_zero h0) hq
      · exact h1
    have hq_eq : (q : ℤ) = 2 * ((q / 2 : ℕ) : ℤ) + 1 := by
      have := Nat.div_add_mod q 2; omega
    set k : ℤ := ((q / 2 : ℕ) : ℤ)
    have hfact : (q : ℤ) ^ 4 - 1 = 8 * (k * (k + 1) * (2 * k ^ 2 + 2 * k + 1)) := by
      rw [hq_eq]; ring
    rw [hfact]
    exact ⟨k * (k + 1) * (2 * k ^ 2 + 2 * k + 1), by ring⟩
  · -- p ≥ 3: 오일러 정리 q^(φ(p^3)) ≡ 1 (mod p^3), φ(p^3) = p^2 * (p - 1)!
    have hphi : Nat.totient (p ^ 3) = p * p * (p - 1) := by
      rw [Nat.totient_prime_pow hp (by norm_num : 0 < 3)]; ring
    have hcop3 : Nat.Coprime q (p ^ 3) := hcop.pow_right 3
    have heuler := Nat.ModEq.pow_totient hcop3
    rw [hphi] at heuler
    -- heuler : q ^ (p * p * (p - 1)) ≡ 1 [MOD p ^ 3]
    have hle : 1 ≤ q ^ (p * p * (p - 1)) := Nat.one_le_pow _ _ (Nat.pos_of_ne_zero fun h0 => by
      subst h0; exact hq (dvd_zero p))
    have hdvd_nat : p ^ 3 ∣ q ^ (p * p * (p - 1)) - 1 :=
      (Nat.modEq_iff_dvd' hle).mp heuler.symm
    have hdvd_int : ((p ^ 3 : ℕ) : ℤ) ∣ ((q ^ (p * p * (p - 1)) - 1 : ℕ) : ℤ) :=
      Int.ofNat_dvd.mpr hdvd_nat
    rw [Nat.cast_sub hle] at hdvd_int
    push_cast at hdvd_int
    exact hdvd_int

/-! ## 2. 순수 $\mathbb{Q}$ 절단 지수·로그 (`truncExp`, `truncLog`) 및 법 $p^{2S}$ 항등식 -/

/-- 절단 지수: `truncExp S a = ∑_{k=0}^{S-1} a^k / k!`. -/
def truncExp (S : ℕ) (a : ℚ) : ℚ :=
  ∑ k ∈ Finset.range S, a ^ k / (k.factorial : ℚ)

/-- 절단 로그: `truncLog S γ = ∑_{k=1}^{S-1} (-1)^(k-1) * γ^k / k`. -/
def truncLog (S : ℕ) (γ : ℚ) : ℚ :=
  ∑ k ∈ Finset.Ico 1 S, ((-1 : ℚ) ^ (k - 1)) * γ ^ k / (k : ℚ)

/-- `ValGe p 3 a`이면 각 항 `a^k / k!`는 `ValGe p (2 * k)`를 만족한다! -/
lemma valGe_pow_div_factorial {p : ℕ} [Fact p.Prime] {a : ℚ} (ha : ValGe p 3 a) (k : ℕ) :
    ValGe p (2 * (k : ℤ)) (a ^ k / (k.factorial : ℚ)) := by
  have h1 := valGe_pow ha k
  have h2 := valGe_div_nat (p := p) (Nat.factorial_ne_zero k) h1
  have hfac := padicVal_factorial_le (p := p) k
  refine valGe_mono ?_ h2
  omega

/-- `ValGe p 3 γ`이면 각 로그 항 `(-1)^(k-1) * γ^k / k` ($k \ge 1$)는 `ValGe p (2 * k + 1)`를 만족한다! -/
lemma valGe_log_term {p : ℕ} [Fact p.Prime] {γ : ℚ} (hγ : ValGe p 3 γ) {k : ℕ} (hk : 1 ≤ k) :
    ValGe p (2 * (k : ℤ) + 1) (((-1 : ℚ) ^ (k - 1)) * γ ^ k / (k : ℚ)) := by
  have hpow := valGe_pow hγ k
  have hsign : ValGe p 0 ((-1 : ℚ) ^ (k - 1)) := by
    have : ((-1 : ℚ) ^ (k - 1)) = (((-1 : ℤ) ^ (k - 1) : ℤ) : ℚ) := by push_cast; rfl
    rw [this]; exact valGe_int_zero _
  have hmul := valGe_mul hsign hpow
  simp only [zero_add] at hmul
  have hdiv := valGe_div_nat (p := p) (by omega : k ≠ 0) hmul
  have hvk := multiplicity_le_pred (p := p) hk
  refine valGe_mono ?_ hdiv
  omega

/-- `ValGe p 3 γ`이면 `ValGe p 3 (truncLog S γ)`! -/
lemma valGe_truncLog {p : ℕ} [Fact p.Prime] {γ : ℚ} (hγ : ValGe p 3 γ) (S : ℕ) :
    ValGe p 3 (truncLog S γ) := by
  unfold truncLog
  refine valGe_sum fun k hk => ?_
  have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
  refine valGe_mono ?_ (valGe_log_term hγ hk1)
  omega

/-- `ValGe p 3 a`이면 `ValGe p 0 (truncExp S a)`! -/
lemma valGe_truncExp {p : ℕ} [Fact p.Prime] {a : ℚ} (ha : ValGe p 3 a) (S : ℕ) :
    ValGe p 0 (truncExp S a) := by
  unfold truncExp
  refine valGe_sum fun k _ => valGe_mono (by omega) (valGe_pow_div_factorial ha k)

/-- **정리 26.1 (절단 지수 덧셈 법칙)**:
`ValGe p 3 a`, `ValGe p 3 b`이면
`ValGe p (2 * S) (truncExp S a * truncExp S b - truncExp S (a + b))`! -/
lemma truncExp_add_valGe {p : ℕ} [Fact p.Prime] (S : ℕ) {a b : ℚ}
    (ha : ValGe p 3 a) (hb : ValGe p 3 b) :
    ValGe p (2 * (S : ℤ)) (truncExp S a * truncExp S b - truncExp S (a + b)) := by
  unfold truncExp
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  -- (a + b)^k / k! = ∑_{i+j=k} (a^i / i!) * (b^j / j!)
  have hbinom : ∀ k : ℕ, (a + b) ^ k / (k.factorial : ℚ) =
      ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal k,
        (a ^ ij.1 / (ij.1.factorial : ℚ)) * (b ^ ij.2 / (ij.2.factorial : ℚ)) := by
    intro k
    rw [add_pow, Finset.sum_div]
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j =>
      (a ^ i / (i.factorial : ℚ)) * (b ^ j / (j.factorial : ℚ))) k]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hch : (k.choose i : ℚ) * (i.factorial : ℚ) * ((k - i).factorial : ℚ) = (k.factorial : ℚ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hik
    have hki_ne : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hi_ne : (i.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
    have hsub_ne : ((k - i).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k - i))
    field_simp [hki_ne, hi_ne, hsub_ne]
    rw [← hch]; ring
  -- S 영역을 i + j < S 와 i + j ≥ S 로 분할!
  let low : Finset (ℕ × ℕ) := (Finset.range S ×ˢ Finset.range S).filter (fun ij => ij.1 + ij.2 < S)
  let high : Finset (ℕ × ℕ) := (Finset.range S ×ˢ Finset.range S).filter (fun ij => ¬ (ij.1 + ij.2 < S))
  have hsplit : ∑ ij ∈ Finset.range S ×ˢ Finset.range S,
      (a ^ ij.1 / (ij.1.factorial : ℚ)) * (b ^ ij.2 / (ij.2.factorial : ℚ)) =
      (∑ ij ∈ low, (a ^ ij.1 / (ij.1.factorial : ℚ)) * (b ^ ij.2 / (ij.2.factorial : ℚ))) +
      (∑ ij ∈ high, (a ^ ij.1 / (ij.1.factorial : ℚ)) * (b ^ ij.2 / (ij.2.factorial : ℚ))) :=
    (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  have hlow_eq : ∑ ij ∈ low, (a ^ ij.1 / (ij.1.factorial : ℚ)) * (b ^ ij.2 / (ij.2.factorial : ℚ)) =
      ∑ k ∈ Finset.range S, (a + b) ^ k / (k.factorial : ℚ) := by
    simp_rw [hbinom]
    rw [← Finset.sum_biUnion]
    · congr 1
      ext ⟨i, j⟩
      simp only [low, Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_biUnion,
        Finset.HasAntidiagonal.mem_antidiagonal]
      constructor
      · rintro ⟨⟨_, _⟩, hlt⟩; exact ⟨i + j, hlt, rfl⟩
      · rintro ⟨k, hk, rfl⟩; exact ⟨⟨by omega, by omega⟩, hk⟩
    · intro k₁ _ k₂ _ hne
      show Disjoint _ _
      rw [Finset.disjoint_left]
      intro ij h1 h2
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at h1 h2
      exact hne (h1.symm.trans h2)
  rw [hsplit, hlow_eq, add_sub_cancel_left]
  refine valGe_sum fun ij hij => ?_
  have hge : S ≤ ij.1 + ij.2 := by
    have := (Finset.mem_filter.mp hij).2; omega
  have h1 := valGe_pow_div_factorial ha ij.1
  have h2 := valGe_pow_div_factorial hb ij.2
  refine valGe_mono ?_ (valGe_mul h1 h2)
  omega

/-- 절단 지수 거듭제곱 법칙: `ValGe p (2 * S) ((truncExp S a)^m - truncExp S (m * a))`. -/
lemma truncExp_pow_valGe {p : ℕ} [Fact p.Prime] (S : ℕ) {a : ℚ}
    (ha : ValGe p 3 a) : ∀ m : ℕ,
    ValGe p (2 * (S : ℤ)) ((truncExp S a) ^ m - truncExp S ((m : ℚ) * a))
  | 0 => by
    by_cases hS : S = 0
    · subst hS; simp only [Nat.cast_zero, mul_zero, pow_zero, truncExp, Finset.range_zero, Finset.sum_empty, sub_zero]; exact valGe_nat_zero 1
    · have h0 : truncExp S 0 = 1 := by
        unfold truncExp
        rw [Finset.sum_eq_single 0]
        · simp
        · intro k _ hk; simp [zero_pow hk]
        · intro h; exact absurd (Finset.mem_range.mpr (Nat.pos_of_ne_zero hS)) h
      simp [h0, valGe_zero]
  | m + 1 => by
    have ih := truncExp_pow_valGe S ha m
    have hma : ValGe p 3 ((m : ℚ) * a) := by
      simpa using valGe_mul (valGe_nat_zero (p := p) m) ha
    have hadd := truncExp_add_valGe S hma ha
    have hrew : (truncExp S a) ^ (m + 1) - truncExp S (((m + 1 : ℕ) : ℚ) * a) =
        ((truncExp S a) ^ m - truncExp S ((m : ℚ) * a)) * truncExp S a +
        (truncExp S ((m : ℚ) * a) * truncExp S a - truncExp S ((m : ℚ) * a + a)) := by
      push_cast; rw [pow_succ, add_mul, one_mul]; ring
    rw [hrew]
    refine valGe_add ?_ hadd
    simpa using valGe_mul ih (valGe_truncExp ha S)

/-- **정리 26.2 (절단 지수·로그 역함수 법칙)**:
`ValGe p 3 γ`이면 `ValGe p (2 * S) (truncExp S (truncLog S γ) - (1 + γ))`!
순수 형식 다항식 미분방정식 `(1 + X) * P'(X) ≡ P(X) (mod X^(S-1))`에 의한 완전 대수적 증명! -/
lemma truncExp_truncLog_valGe {p : ℕ} [Fact p.Prime] (S : ℕ) {γ : ℚ}
    (hγ : ValGe p 3 γ) :
    ValGe p (2 * (S : ℤ)) (truncExp S (truncLog S γ) - (1 + γ)) := by
  by_cases hS0 : S = 0
  · subst hS0
    simp only [Nat.cast_zero, mul_zero, truncExp, Finset.range_zero, Finset.sum_empty, zero_sub]
    exact valGe_neg (valGe_add (valGe_nat_zero 1) (valGe_mono (by omega) hγ))
  by_cases hS1 : S = 1
  · subst hS1
    simp only [Nat.cast_one, mul_one, truncExp, truncLog, Finset.range_one, Finset.sum_singleton,
      pow_zero, Nat.factorial_zero, Nat.cast_one, div_one]
    have : (1 : ℚ) - (1 + γ) = -γ := by ring
    rw [this]
    exact valGe_neg (valGe_mono (by omega) hγ)
  have hS2 : 2 ≤ S := by omega
  -- 1) 다항식 E_poly(X) = ∑_{m < S} X^m / m!, L_poly(X) = ∑_{1 ≤ k < S} (-1)^(k-1) X^k / k,
  --    P(X) = E_poly(L_poly(X)) ∈ ℚ[X] 를 정의하고, 차수 < S 의 계수가 정확히 1 + X 임을 증명!
  let E_poly : ℚ[X] := ∑ m ∈ Finset.range S, C ((m.factorial : ℚ)⁻¹) * X ^ m
  let L_poly : ℚ[X] := ∑ k ∈ Finset.Ico 1 S, C (((-1 : ℚ) ^ (k - 1)) / (k : ℚ)) * X ^ k
  let P_poly : ℚ[X] := E_poly.comp L_poly
  have hL_coeff0 : L_poly.coeff 0 = 0 := by
    simp only [L_poly, finset_sum_coeff, coeff_C_mul, coeff_X_pow]
    refine Finset.sum_eq_zero fun k hk => ?_
    have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
    have hne : (0 : ℕ) ≠ k := by omega
    simp [hne]
  have hL_eval0 : L_poly.eval 0 = 0 := by rw [← coeff_zero_eq_eval_zero, hL_coeff0]
  have hE_deriv : Polynomial.derivative E_poly =
      ∑ m ∈ Finset.range (S - 1), C ((m.factorial : ℚ)⁻¹) * X ^ m := by
    dsimp only [E_poly]
    rw [map_sum]
    have hsplit : Finset.range S = insert 0 ((Finset.range (S - 1)).image (· + 1)) := by
      ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_image]
      constructor
      · intro hk; cases k with | zero => left; rfl | succ k => right; exact ⟨k, by omega, rfl⟩
      · rintro (rfl | ⟨k, hk, rfl⟩) <;> omega
    rw [hsplit, Finset.sum_insert (by simp), Finset.sum_image (by intro a _ b _ h; exact Nat.succ.inj h)]
    simp only [pow_zero, mul_one, derivative_C, zero_add]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [derivative_C_mul, derivative_X_pow, Nat.add_sub_cancel, ← mul_assoc, ← map_mul]
    congr 2
    rw [Nat.factorial_succ]; push_cast
    have hm1 : ((m : ℚ) + 1) ≠ 0 := by positivity
    have hmf : (m.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    field_simp [hm1, hmf]
  have hL_deriv : Polynomial.derivative L_poly =
      ∑ k ∈ Finset.range (S - 1), C ((-1 : ℚ) ^ k) * X ^ k := by
    dsimp only [L_poly]
    rw [map_sum]
    have himg : Finset.Ico 1 S = (Finset.range (S - 1)).image (· + 1) := by
      ext k; simp only [Finset.mem_Ico, Finset.mem_image, Finset.mem_range]
      constructor
      · intro ⟨h1, h2⟩; exact ⟨k - 1, by omega, by omega⟩
      · rintro ⟨j, hj, rfl⟩; omega
    rw [himg, Finset.sum_image (by intro a _ b _ h; exact Nat.succ.inj h)]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [derivative_C_mul, derivative_X_pow, Nat.add_sub_cancel, ← mul_assoc, ← map_mul]
    congr 2
    have hk1 : ((k + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
    field_simp [hk1]
  -- (1 + X) * L_poly' = 1 - (-X)^(S-1)
  have h1X_L' : (1 + X) * Polynomial.derivative L_poly = 1 - (-X) ^ (S - 1) := by
    rw [hL_deriv]
    have hrew : ∑ k ∈ Finset.range (S - 1), C ((-1 : ℚ) ^ k) * X ^ k =
        ∑ k ∈ Finset.range (S - 1), (-X) ^ k := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [show (-X : ℚ[X]) = C (-1 : ℚ) * X by simp, mul_pow, ← map_pow (C : ℚ →+* ℚ[X]) (-1 : ℚ) k]
    rw [hrew]
    have hgeom := geom_sum_mul (-X : ℚ[X]) (S - 1)
    -- (∑ (-X)^k) * (-X - 1) = (-X)^(S-1) - 1 ⇒ (1 + X) * (∑ (-X)^k) = 1 - (-X)^(S-1)!
    have hneg : (1 + X) * ∑ k ∈ Finset.range (S - 1), (-X : ℚ[X]) ^ k =
        -((∑ k ∈ Finset.range (S - 1), (-X : ℚ[X]) ^ k) * ((-X : ℚ[X]) - 1)) := by ring
    rw [hneg, hgeom]; ring
  -- X^(S-1) ∣ L_poly^(S-1) 이므로 coeff k (L_poly^(S-1)) = 0 for k < S - 1!
  have hL_pow_coeff : ∀ (m k : ℕ), k < m → (L_poly ^ m).coeff k = 0 := by
    intro m
    induction m with
    | zero => intro k hk; omega
    | succ m ih =>
      intro k hk
      rw [pow_succ, coeff_mul]
      refine Finset.sum_eq_zero fun ab hab => ?_
      have hsum : ab.1 + ab.2 = k := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
      by_cases hb0 : ab.2 = 0
      · rw [hb0, hL_coeff0, mul_zero]
      · have ha_lt : ab.1 < m := by omega
        rw [ih ab.1 ha_lt, zero_mul]
  -- (1 + X) * P_poly' - P_poly 의 k < S - 1 계수가 모두 0!
  have hode_coeff : ∀ k < S - 1, ((1 + X) * Polynomial.derivative P_poly - P_poly).coeff k = 0 := by
    intro k hk
    have hP_deriv : Polynomial.derivative P_poly =
        (Polynomial.derivative E_poly).comp L_poly * Polynomial.derivative L_poly := by
      rw [derivative_comp, mul_comm]
    have hE_split : E_poly = Polynomial.derivative E_poly +
        C (((S - 1).factorial : ℚ)⁻¹) * X ^ (S - 1) := by
      dsimp only [E_poly]
      rw [hE_deriv]
      have hlast : Finset.range S = insert (S - 1) (Finset.range (S - 1)) := by
        ext j; simp only [Finset.mem_range, Finset.mem_insert]; omega
      rw [hlast, Finset.sum_insert (by simp)]; ring
    have hP_sub : (Polynomial.derivative E_poly).comp L_poly =
        P_poly - C (((S - 1).factorial : ℚ)⁻¹) * L_poly ^ (S - 1) := by
      have h1 : P_poly = (Polynomial.derivative E_poly).comp L_poly +
          (C (((S - 1).factorial : ℚ)⁻¹) * X ^ (S - 1)).comp L_poly := by
        dsimp only [P_poly]; nth_rw 1 [hE_split]; rw [add_comp]
      rw [mul_comp, C_comp, pow_comp, X_comp] at h1
      linear_combination -h1
    have hident : (1 + X) * Polynomial.derivative P_poly - P_poly =
        -(P_poly * (-X) ^ (S - 1)) -
        C (((S - 1).factorial : ℚ)⁻¹) * L_poly ^ (S - 1) * (1 - (-X) ^ (S - 1)) := by
      rw [hP_deriv, hP_sub]
      calc (1 + X) * ((P_poly - C (((S - 1).factorial : ℚ)⁻¹) * L_poly ^ (S - 1)) * Polynomial.derivative L_poly) - P_poly
          = (P_poly - C (((S - 1).factorial : ℚ)⁻¹) * L_poly ^ (S - 1)) *
              ((1 + X) * Polynomial.derivative L_poly) - P_poly := by ring
        _ = (P_poly - C (((S - 1).factorial : ℚ)⁻¹) * L_poly ^ (S - 1)) * (1 - (-X) ^ (S - 1)) - P_poly := by
              rw [h1X_L']
        _ = _ := by ring
    rw [hident, coeff_sub, coeff_neg]
    have ht1 : (P_poly * (-X) ^ (S - 1)).coeff k = 0 := by
      rw [neg_eq_neg_one_mul, mul_pow, ← C_1, ← C_neg, ← C_pow, ← mul_assoc, coeff_mul_X_pow']
      simp [show ¬ (S - 1 ≤ k) by omega]
    have ht2 : (C (((S - 1).factorial : ℚ)⁻¹) * L_poly ^ (S - 1) * (1 - (-X) ^ (S - 1))).coeff k = 0 := by
      rw [mul_assoc, coeff_C_mul, coeff_mul]
      refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun ab hab => ?_)
      have hsum : ab.1 + ab.2 = k := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
      rw [hL_pow_coeff (S - 1) ab.1 (by omega), zero_mul]
    rw [ht1, ht2]; ring
  -- 귀납법: P_poly.coeff 0 = 1, P_poly.coeff 1 = 1, 그리고 2 ≤ k < S 에 대해 P_poly.coeff k = 0!
  have hP0 : P_poly.coeff 0 = 1 := by
    rw [coeff_zero_eq_eval_zero]
    dsimp only [P_poly, E_poly]
    rw [eval_comp, hL_eval0, eval_finset_sum]
    rw [Finset.sum_eq_single 0]
    · simp
    · intro m _ hm; simp [zero_pow hm]
    · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
  have hrec : ∀ k, 1 ≤ k → k < S →
      (k : ℚ) * P_poly.coeff k = (2 - (k : ℚ)) * P_poly.coeff (k - 1) := by
    intro k hk1 hkS
    have h0 := hode_coeff (k - 1) (by omega)
    rw [coeff_sub, add_mul, one_mul, coeff_add] at h0
    have hdp1 : (Polynomial.derivative P_poly).coeff (k - 1) = (k : ℚ) * P_poly.coeff k := by
      rw [coeff_derivative, show k - 1 + 1 = k by omega]
      have hcast : ((k - 1 : ℕ) : ℚ) = (k : ℚ) - 1 := by rw [Nat.cast_sub hk1]; simp
      rw [hcast]; ring
    have hdp2 : (X * Polynomial.derivative P_poly).coeff (k - 1) =
        ((k - 1 : ℕ) : ℚ) * P_poly.coeff (k - 1) := by
      by_cases h1 : k - 1 = 0
      · rw [h1, coeff_X_mul_zero]; simp
      · have hsucc : k - 1 = (k - 2) + 1 := by omega
        nth_rw 1 [hsucc]
        rw [coeff_X_mul, coeff_derivative, show k - 2 + 1 = k - 1 by omega]
        have hcast2 : ((k - 2 : ℕ) : ℚ) + 1 = ((k - 1 : ℕ) : ℚ) := by
          have : k - 2 + 1 = k - 1 := by omega
          exact_mod_cast this
        rw [hcast2]; ring
    rw [hdp1, hdp2] at h0
    have hcast : ((k - 1 : ℕ) : ℚ) = (k : ℚ) - 1 := by
      rw [Nat.cast_sub hk1]; simp
    rw [hcast] at h0
    linarith only [h0]
  have hP1 : P_poly.coeff 1 = 1 := by
    have h := hrec 1 (by omega) hS2
    simp only [Nat.cast_one, one_mul, Nat.sub_self, hP0] at h
    linarith only [h]
  have hP_zero : ∀ k, 2 ≤ k → k < S → P_poly.coeff k = 0 := by
    intro k hk2 hkS
    induction k with
    | zero => omega
    | succ k ih =>
      by_cases hk1 : k = 1
      · subst hk1
        have h := hrec 2 (by omega) hkS
        norm_num at h
        exact h
      · have h := hrec (k + 1) (by omega) hkS
        rw [Nat.add_sub_cancel, ih (by omega) (by omega), mul_zero] at h
        have hne : ((k + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
        exact (mul_eq_zero.mp h).resolve_left hne
  -- 이제 P_poly - (1 + X) 는 오직 차수 ≥ S 항만 가지므로,
  -- P_poly.eval γ - (1 + γ) = ∑_{k ≥ S} (P_poly.coeff k) * γ^k!
  -- 각 k ≥ S 에 대해, P_poly = ∑_{m < S} (1/m!) * L_poly^m 에서
  -- [X^k] (L_poly^m) 는 ∑_{j_1 + ... + j_m = k, 1 ≤ j_r < S} ∏ (-1)^(j_r-1)/j_r 이므로
  -- ((1/m!) * [X^k](L_poly^m)) * γ^k 는 ValGe p (2*k) ≥ ValGe p (2*S) 를 만족!
  have hP_eval : P_poly.eval γ = truncExp S (truncLog S γ) := by
    dsimp only [P_poly, E_poly, L_poly, truncExp, truncLog]
    rw [eval_comp, eval_finset_sum, eval_finset_sum]
    have hL_ev : ∑ k ∈ Finset.Ico 1 S, (C (((-1 : ℚ) ^ (k - 1)) / (k : ℚ)) * X ^ k).eval γ =
        ∑ k ∈ Finset.Ico 1 S, (-1 : ℚ) ^ (k - 1) * γ ^ k / (k : ℚ) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      simp [eval_mul, eval_C, eval_pow, eval_X]; ring
    rw [hL_ev]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp [eval_mul, eval_C, eval_pow, eval_X, div_eq_inv_mul]
  rw [← hP_eval]
  -- P_poly - (1 + X) 를 항별로 전개: (P_poly - (1 + X)).eval γ = ∑_{k ∈ range (P_poly.natDegree + 1), k ≥ S} P_poly.coeff k * γ^k
  have heval_diff : P_poly.eval γ - (1 + γ) =
      ∑ k ∈ (Finset.range (P_poly.natDegree + 1)).filter (S ≤ ·), P_poly.coeff k * γ ^ k := by
    rw [eval_eq_sum_range]
    have hsplit := (Finset.sum_filter_add_sum_filter_not (Finset.range (P_poly.natDegree + 1)) (S ≤ ·)
      (fun k => P_poly.coeff k * γ ^ k)).symm
    rw [hsplit]
    have hlt_sum : ∑ k ∈ (Finset.range (P_poly.natDegree + 1)).filter (fun k => ¬ S ≤ k),
        P_poly.coeff k * γ ^ k = 1 + γ := by
      have h0_mem : 0 ∈ (Finset.range (P_poly.natDegree + 1)).filter (fun k => ¬ S ≤ k) := by
        simp [Finset.mem_filter, Finset.mem_range]; omega
      have h1_mem : 1 ∈ (Finset.range (P_poly.natDegree + 1)).filter (fun k => ¬ S ≤ k) := by
        have hdeg : 1 ≤ P_poly.natDegree := by
          by_contra hlt
          have hd0 : P_poly.natDegree = 0 := by omega
          have h1z : P_poly.coeff 1 = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
          linarith only [hP1, h1z]
        simp [Finset.mem_filter, Finset.mem_range]; omega
      rw [← Finset.sum_subset (show ({0, 1} : Finset ℕ) ⊆
          (Finset.range (P_poly.natDegree + 1)).filter (fun k => ¬ S ≤ k) by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption)]
      · rw [Finset.sum_pair (by norm_num : (0 : ℕ) ≠ 1), hP0, hP1]; ring
      · intro k hk hnot
        have hklt : k < S := by have := (Finset.mem_filter.mp hk).2; omega
        have hk2 : 2 ≤ k := by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot; omega
        rw [hP_zero k hk2 hklt, zero_mul]
    rw [hlt_sum]; ring
  rw [heval_diff]
  -- 핵심: 모든 m, k 에 대해 ValGe p (2 * k + m) ((L_poly ^ m).coeff k * γ ^ k)!
  have hLpow_val : ∀ (m k : ℕ), ValGe p (2 * (k : ℤ) + (m : ℤ)) ((L_poly ^ m).coeff k * γ ^ k) := by
    intro m
    induction m with
    | zero =>
      intro k
      by_cases hk : k = 0
      · subst hk; simp; right; simp [padicValRat.one]
      · simp [coeff_one, hk, valGe_zero]
    | succ m ih =>
      intro k
      rw [pow_succ, coeff_mul, Finset.sum_mul]
      refine valGe_sum fun ab hab => ?_
      have hsum : ab.1 + ab.2 = k := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
      rw [show γ ^ k = γ ^ ab.1 * γ ^ ab.2 by rw [← pow_add, hsum]]
      rw [show (L_poly ^ m).coeff ab.1 * L_poly.coeff ab.2 * (γ ^ ab.1 * γ ^ ab.2) =
          ((L_poly ^ m).coeff ab.1 * γ ^ ab.1) * (L_poly.coeff ab.2 * γ ^ ab.2) by ring]
      have h1 := ih ab.1
      have h2 : ValGe p (2 * (ab.2 : ℤ) + 1) (L_poly.coeff ab.2 * γ ^ ab.2) := by
        dsimp only [L_poly]
        rw [finset_sum_coeff]
        by_cases hmem : ab.2 ∈ Finset.Ico 1 S
        · rw [Finset.sum_eq_single ab.2]
          · simp only [coeff_C_mul, coeff_X_pow, ↓reduceIte, mul_one]
            have hk1 : 1 ≤ ab.2 := (Finset.mem_Ico.mp hmem).1
            have hlt := valGe_log_term hγ hk1
            rwa [show ((-1 : ℚ) ^ (ab.2 - 1) / (ab.2 : ℚ)) * γ ^ ab.2 =
                (-1 : ℚ) ^ (ab.2 - 1) * γ ^ ab.2 / (ab.2 : ℚ) by ring]
          · intro j _ hne; simp [coeff_C_mul, coeff_X_pow, Ne.symm hne]
          · intro h; exact absurd hmem h
        · have h0 : ∑ j ∈ Finset.Ico 1 S, (C ((-1 : ℚ) ^ (j - 1) / (j : ℚ)) * X ^ j).coeff ab.2 = 0 := by
            refine Finset.sum_eq_zero fun j hj => ?_
            have hne : ab.2 ≠ j := fun h => hmem (h ▸ hj)
            simp [coeff_C_mul, coeff_X_pow, hne]
          rw [h0, zero_mul]; exact valGe_zero _ _
      refine valGe_mono ?_ (valGe_mul h1 h2)
      omega
  refine valGe_sum fun k hk => ?_
  have hkS : S ≤ k := (Finset.mem_filter.mp hk).2
  -- P_poly.coeff k * γ^k = ∑_{m < S} ((L_poly^m).coeff k * γ^k) / m!
  have hPcoeff : P_poly.coeff k * γ ^ k =
      ∑ m ∈ Finset.range S, ((L_poly ^ m).coeff k * γ ^ k) / (m.factorial : ℚ) := by
    have hP_sum : P_poly = ∑ m ∈ Finset.range S, C ((m.factorial : ℚ)⁻¹) * L_poly ^ m := by
      dsimp only [P_poly, E_poly]
      rw [sum_comp]
      refine Finset.sum_congr rfl fun m _ => by rw [mul_comp, C_comp, pow_comp, X_comp]
    rw [hP_sum, finset_sum_coeff, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [coeff_C_mul]; ring
  rw [hPcoeff]
  refine valGe_sum fun m _ => ?_
  have h1 := valGe_div_nat (p := p) (Nat.factorial_ne_zero m) (hLpow_val m k)
  have hfac := padicVal_factorial_le (p := p) m
  refine valGe_mono ?_ h1
  omega

lemma exp_prod_valGe {p n : ℕ} [Fact p.Prime] (S : ℕ)
    {Q : Fin n → ℕ} (hQ : ∀ i, ValGe p 3 ((Q i : ℚ) - 1))
    (v : Fin n → ℕ) :
    ValGe p (2 * (S : ℤ))
      (truncExp S (∑ i, (v i : ℚ) * truncLog S ((Q i : ℚ) - 1)) -
      ∏ i, (Q i : ℚ) ^ v i) := by
  let L : Fin n → ℚ := fun i => truncLog S ((Q i : ℚ) - 1)
  have hL3 : ∀ i, ValGe p 3 (L i) := fun i => valGe_truncLog (hQ i) S
  -- 보조: 임의의 지수 벡터 w 에 대해 truncExp S (∑ w_i * L_i) ≡ ∏ Q_i^{w_i} (mod p^{2S})!
  have hexp_prod : ∀ w : Fin n → ℕ,
      ValGe p (2 * (S : ℤ))
        (truncExp S (∑ i : Fin n, (w i : ℚ) * L i) - ∏ i : Fin n, (Q i : ℚ) ^ (w i)) := by
    intro w
    -- 단계 1: truncExp S (∑ w_i L_i) ≡ ∏ truncExp S (w_i L_i) (mod p^{2S})
    have hstep1 : ∀ s : Finset (Fin n),
        ValGe p (2 * (S : ℤ))
          (truncExp S (∑ i ∈ s, (w i : ℚ) * L i) - ∏ i ∈ s, truncExp S ((w i : ℚ) * L i)) := by
      intro s
      classical
      induction s using Finset.induction_on with
      | empty =>
        simp only [Finset.sum_empty, Finset.prod_empty]
        by_cases hS : S = 0
        · subst hS; simp only [Nat.cast_zero, mul_zero, truncExp, Finset.range_zero, Finset.sum_empty, zero_sub]; exact valGe_neg (valGe_nat_zero 1)
        · have h0 : truncExp S 0 = 1 := by
            unfold truncExp
            rw [Finset.sum_eq_single 0]
            · simp
            · intro k _ hk; simp [zero_pow hk]
            · intro h; exact absurd (Finset.mem_range.mpr (Nat.pos_of_ne_zero hS)) h
          simp [h0, valGe_zero]
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.prod_insert ha]
        have ha3 : ValGe p 3 ((w a : ℚ) * L a) := by
          simpa using valGe_mul (valGe_nat_zero (p := p) (w a)) (hL3 a)
        have hs3 : ValGe p 3 (∑ i ∈ s, (w i : ℚ) * L i) :=
          valGe_sum fun i _ => by simpa using valGe_mul (valGe_nat_zero (p := p) (w i)) (hL3 i)
        have hadd := valGe_neg (truncExp_add_valGe S ha3 hs3)
        have hrew : truncExp S ((w a : ℚ) * L a + ∑ i ∈ s, (w i : ℚ) * L i) -
            truncExp S ((w a : ℚ) * L a) * ∏ i ∈ s, truncExp S ((w i : ℚ) * L i) =
            -(truncExp S ((w a : ℚ) * L a) * truncExp S (∑ i ∈ s, (w i : ℚ) * L i) -
              truncExp S ((w a : ℚ) * L a + ∑ i ∈ s, (w i : ℚ) * L i)) +
            truncExp S ((w a : ℚ) * L a) *
              (truncExp S (∑ i ∈ s, (w i : ℚ) * L i) - ∏ i ∈ s, truncExp S ((w i : ℚ) * L i)) := by ring
        rw [hrew]
        refine valGe_add hadd ?_
        simpa using valGe_mul (valGe_truncExp ha3 S) ih
    -- 단계 2: 각 i 에 대해 truncExp S (w_i L_i) ≡ (truncExp S (L_i))^{w_i} ≡ Q_i^{w_i} (mod p^{2S})!
    have hstep2 : ∀ i : Fin n,
        ValGe p (2 * (S : ℤ)) (truncExp S ((w i : ℚ) * L i) - (Q i : ℚ) ^ (w i)) := by
      intro i
      have hp1 := valGe_neg (truncExp_pow_valGe S (hL3 i) (w i))
      have hbase := truncExp_truncLog_valGe S (hQ i)
      have hbase' : ValGe p (2 * (S : ℤ)) (truncExp S (L i) - (Q i : ℚ)) := by
        simpa [L] using hbase
      -- x^m - y^m = (x - y) * ∑_{r < m} x^r * y^{m-1-r}
      have hpow_diff : ValGe p (2 * (S : ℤ)) ((truncExp S (L i)) ^ (w i) - (Q i : ℚ) ^ (w i)) := by
        rw [sub_eq_add_neg]
        have hgeom : (truncExp S (L i)) ^ (w i) - (Q i : ℚ) ^ (w i) =
            (truncExp S (L i) - (Q i : ℚ)) *
              ∑ r ∈ Finset.range (w i), (truncExp S (L i)) ^ r * (Q i : ℚ) ^ (w i - 1 - r) := by
          have := geom_sum₂_mul (truncExp S (L i)) (Q i : ℚ) (w i)
          linarith only [this]
        rw [← sub_eq_add_neg, hgeom]
        have hsum0 : ValGe p 0 (∑ r ∈ Finset.range (w i), (truncExp S (L i)) ^ r * (Q i : ℚ) ^ (w i - 1 - r)) :=
          valGe_sum fun r _ => by
            have h1 := valGe_pow (valGe_truncExp (hL3 i) S) r
            have h2 := valGe_pow (valGe_nat_zero (p := p) (Q i)) (w i - 1 - r)
            simpa using valGe_mul h1 h2
        simpa using valGe_mul hbase' hsum0
      have hrew : truncExp S ((w i : ℚ) * L i) - (Q i : ℚ) ^ (w i) =
          -((truncExp S (L i)) ^ (w i) - truncExp S ((w i : ℚ) * L i)) +
          ((truncExp S (L i)) ^ (w i) - (Q i : ℚ) ^ (w i)) := by ring
      rw [hrew]; exact valGe_add hp1 hpow_diff
    -- 단계 3: ∏ A_i - ∏ B_i (각 A_i, B_i ∈ Z_(p), A_i ≡ B_i mod p^{2S}) ⇒ ValGe p (2*S)!
    have hprod_diff : ∀ s : Finset (Fin n),
        ValGe p (2 * (S : ℤ))
          (∏ i ∈ s, truncExp S ((w i : ℚ) * L i) - ∏ i ∈ s, (Q i : ℚ) ^ (w i)) := by
      intro s
      classical
      induction s using Finset.induction_on with
      | empty => simp [valGe_zero]
      | insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha]
        have hrew : truncExp S ((w a : ℚ) * L a) * (∏ i ∈ s, truncExp S ((w i : ℚ) * L i)) -
            (Q a : ℚ) ^ (w a) * (∏ i ∈ s, (Q i : ℚ) ^ (w i)) =
            (truncExp S ((w a : ℚ) * L a) - (Q a : ℚ) ^ (w a)) * (∏ i ∈ s, truncExp S ((w i : ℚ) * L i)) +
            (Q a : ℚ) ^ (w a) * (∏ i ∈ s, truncExp S ((w i : ℚ) * L i) - ∏ i ∈ s, (Q i : ℚ) ^ (w i)) := by ring
        rw [hrew]
        have hA0 : ValGe p 0 (∏ i ∈ s, truncExp S ((w i : ℚ) * L i)) := by
          have := valGe_prod (s := s) (g := fun _ => 0) fun i _ =>
            valGe_truncExp (by simpa using valGe_mul (valGe_nat_zero (p := p) (w i)) (hL3 i)) S
          simpa using this
        have hQ0 : ValGe p 0 ((Q a : ℚ) ^ (w a)) := by
          simpa using valGe_pow (valGe_nat_zero (p := p) (Q a)) (w a)
        exact valGe_add (by simpa using valGe_mul (hstep2 a) hA0) (by simpa using valGe_mul hQ0 ih)
    have hcomb : truncExp S (∑ i : Fin n, (w i : ℚ) * L i) - ∏ i : Fin n, (Q i : ℚ) ^ (w i) =
        (truncExp S (∑ i : Fin n, (w i : ℚ) * L i) - ∏ i : Fin n, truncExp S ((w i : ℚ) * L i)) +
        (∏ i : Fin n, truncExp S ((w i : ℚ) * L i) - ∏ i : Fin n, (Q i : ℚ) ^ (w i)) := by ring
    rw [hcomb]; exact valGe_add (hstep1 Finset.univ) (hprod_diff Finset.univ)
  exact hexp_prod v

/-- **정리 26.3 (지수 선형 결합에서 절단 로그 선형 형식 평가로)**:
`p^V ∣ ∏ Q_i^{u_i} - ∏ Q_i^{v_i}`이고 `∀ i, ValGe p 3 (Q_i - 1)`이면
`ValGe p (min V (2 * S)) (∑ i, (u_i - v_i) * truncLog S (Q_i - 1))`! -/
lemma linear_form_truncLog_valGe {p n : ℕ} [Fact p.Prime] (S V : ℕ)
    {Q : Fin n → ℕ} (hQ : ∀ i, ValGe p 3 ((Q i : ℚ) - 1))
    {u v : Fin n → ℕ}
    (hdvd : ((p : ℤ) ^ V) ∣ (∏ i : Fin n, (Q i : ℤ) ^ (u i) - ∏ i : Fin n, (Q i : ℤ) ^ (v i))) :
    ValGe p (min (V : ℤ) (2 * (S : ℤ)))
      (∑ i : Fin n, (((u i : ℤ) - (v i : ℤ) : ℤ) : ℚ) * truncLog S ((Q i : ℚ) - 1)) := by
  let L : Fin n → ℚ := fun i => truncLog S ((Q i : ℚ) - 1)
  have hL3 : ∀ i, ValGe p 3 (L i) := fun i => valGe_truncLog (hQ i) S
  have hexp_prod := exp_prod_valGe S hQ
  -- 이제 α_u = ∑ u_i L_i, α_v = ∑ v_i L_i, Λ = α_u - α_v!
  let α_u : ℚ := ∑ i : Fin n, (u i : ℚ) * L i
  let α_v : ℚ := ∑ i : Fin n, (v i : ℚ) * L i
  let Λ : ℚ := α_u - α_v
  have hΛ_eq : ∑ i : Fin n, (((u i : ℤ) - (v i : ℤ) : ℤ) : ℚ) * L i = Λ := by
    dsimp only [Λ, α_u, α_v]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => by push_cast; ring
  rw [hΛ_eq]
  have hαu3 : ValGe p 3 α_u := valGe_sum fun i _ => by simpa using valGe_mul (valGe_nat_zero (p := p) (u i)) (hL3 i)
  have hαv3 : ValGe p 3 α_v := valGe_sum fun i _ => by simpa using valGe_mul (valGe_nat_zero (p := p) (v i)) (hL3 i)
  have hΛ3 : ValGe p 3 Λ := valGe_sub hαu3 hαv3
  set M : ℤ := min (V : ℤ) (2 * (S : ℤ))
  have hdiff_exp : ValGe p M (truncExp S α_u - truncExp S α_v) := by
    have hQdiff : ValGe p (V : ℤ) (∏ i : Fin n, (Q i : ℚ) ^ (u i) - ∏ i : Fin n, (Q i : ℚ) ^ (v i)) := by
      have h1 := valGe_int_of_dvd (p := p) hdvd
      push_cast at h1; exact h1
    have hrew : truncExp S α_u - truncExp S α_v =
        (truncExp S α_u - ∏ i : Fin n, (Q i : ℚ) ^ (u i)) +
        (∏ i : Fin n, (Q i : ℚ) ^ (u i) - ∏ i : Fin n, (Q i : ℚ) ^ (v i)) -
        (truncExp S α_v - ∏ i : Fin n, (Q i : ℚ) ^ (v i)) := by ring
    rw [hrew]
    exact valGe_sub
      (valGe_add (valGe_mono (min_le_right _ _) (hexp_prod u)) (valGe_mono (min_le_left _ _) hQdiff))
      (valGe_mono (min_le_right _ _) (hexp_prod v))
  -- truncExp S Λ - 1 = (truncExp S α_u - truncExp S α_v) * truncExp S (-α_v) + ... (mod p^{2S})!
  have hexp_Λ : ValGe p M (truncExp S Λ - 1) := by
    by_cases hS0 : S = 0
    · subst hS0
      have hM0 : M ≤ 0 := min_le_right _ _
      exact valGe_mono hM0 (by simp [truncExp]; exact valGe_neg (valGe_nat_zero 1))
    have h0 : truncExp S 0 = 1 := by
      unfold truncExp
      rw [Finset.sum_eq_single 0]
      · simp
      · intro k _ hk; simp [zero_pow hk]
      · intro h; exact absurd (Finset.mem_range.mpr (Nat.pos_of_ne_zero hS0)) h
    have h1 := truncExp_add_valGe S hαu3 (valGe_neg hαv3)
    have h2 := truncExp_add_valGe S hαv3 (valGe_neg hαv3)
    rw [add_neg_cancel, h0] at h2
    have hrew : truncExp S Λ - 1 =
        (truncExp S α_u - truncExp S α_v) * truncExp S (-α_v) -
        (truncExp S α_u * truncExp S (-α_v) - truncExp S (α_u + -α_v)) +
        (truncExp S α_v * truncExp S (-α_v) - 1) := by dsimp [Λ]; rw [sub_eq_add_neg α_u α_v]; ring
    rw [hrew]
    exact valGe_add
      (valGe_sub (by simpa using valGe_mul hdiff_exp (valGe_truncExp (valGe_neg hαv3) S))
        (valGe_mono (min_le_right _ _) h1))
      (valGe_mono (min_le_right _ _) h2)
  -- 마지막: truncExp S Λ - 1 = Λ * U_unit (여기서 v_p(U_unit) = 0!) ⇒ ValGe p M Λ!
  by_cases hS0 : S = 0
  · subst hS0; exact valGe_mono (le_trans (min_le_right _ _) (by omega)) hΛ3
  by_cases hS1 : S = 1
  · subst hS1; exact valGe_mono (le_trans (min_le_right _ _) (by omega)) hΛ3
  have hS2 : 2 ≤ S := by omega
  by_cases hΛ0 : Λ = 0
  · exact Or.inl hΛ0
  -- truncExp S Λ - 1 = Λ * (1 + ∑_{k=2}^{S-1} Λ^(k-1) / k!)
  let tail : ℚ := ∑ k ∈ Finset.Ico 2 S, Λ ^ (k - 1) / (k.factorial : ℚ)
  have hfac : truncExp S Λ - 1 = Λ * (1 + tail) := by
    unfold truncExp
    have hsplit : Finset.range S = insert 0 (insert 1 (Finset.Ico 2 S)) := by
      ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
    rw [hsplit, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one]
    dsimp only [tail]
    rw [mul_add, mul_one, Finset.mul_sum]
    have hsum_eq : ∑ k ∈ Finset.Ico 2 S, Λ ^ k / (k.factorial : ℚ) =
        ∑ k ∈ Finset.Ico 2 S, Λ * (Λ ^ (k - 1) / (k.factorial : ℚ)) := by
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk2 : 2 ≤ k := (Finset.mem_Ico.mp hk).1
      rw [← mul_div_assoc, ← pow_succ', Nat.sub_add_cancel (by omega)]
    rw [hsum_eq]; ring
  have htail1 : ValGe p 1 tail := by
    dsimp only [tail]
    refine valGe_sum fun k hk => ?_
    have hk2 : 2 ≤ k := (Finset.mem_Ico.mp hk).1
    have h1 := valGe_div_nat (p := p) (Nat.factorial_ne_zero k) (valGe_pow hΛ3 (k - 1))
    have hfac_k := padicVal_factorial_le (p := p) k
    refine valGe_mono ?_ h1
    omega
  -- 1 + tail ≠ 0 이고 padicValRat p (1 + tail) = 0!
  have hunit_ne : 1 + tail ≠ 0 := by
    intro h0
    have ht_eq : tail = -1 := by linarith only [h0]
    rw [ht_eq] at htail1
    rcases htail1 with h1 | h1
    · norm_num at h1
    · rw [padicValRat.neg, padicValRat.one] at h1; omega
  have hunit_val : padicValRat p (1 + tail) = 0 := by
    by_cases ht0 : tail = 0
    · simp [ht0, padicValRat.one]
    · rcases htail1 with h0 | ht_ge1
      · exact absurd h0 ht0
      · have hne : padicValRat p (1 : ℚ) ≠ padicValRat p tail := by
          rw [padicValRat.one]; omega
        rw [padicValRat.add_eq_min hunit_ne (by norm_num) ht0 hne, padicValRat.one]
        exact min_eq_left (by omega)
  rw [hfac] at hexp_Λ
  rcases hexp_Λ with hprod0 | hle
  · exact absurd hprod0 (mul_ne_zero hΛ0 hunit_ne)
  · right
    rw [padicValRat.mul hΛ0 hunit_ne, hunit_val, add_zero] at hle
    exact hle

/-! ## 3. 순수 $\mathbb{Q}[X]$ Hermite 보간 평가 정리 (`padic_hermite_poly_valGe`) -/

/-- 다항식의 모든 계수가 `ValGe p k`를 만족한다는 술어. -/
def PolyValGe (p : ℕ) (k : ℤ) (P : ℚ[X]) : Prop :=
  ∀ n : ℕ, ValGe p k (P.coeff n)

lemma polyValGe_add {p : ℕ} [Fact p.Prime] {k : ℤ} {P Q : ℚ[X]}
    (hP : PolyValGe p k P) (hQ : PolyValGe p k Q) : PolyValGe p k (P + Q) := fun n => by
  rw [coeff_add]; exact valGe_add (hP n) (hQ n)

lemma polyValGe_sub {p : ℕ} [Fact p.Prime] {k : ℤ} {P Q : ℚ[X]}
    (hP : PolyValGe p k P) (hQ : PolyValGe p k Q) : PolyValGe p k (P - Q) := fun n => by
  rw [coeff_sub]; exact valGe_sub (hP n) (hQ n)

lemma polyValGe_mul {p : ℕ} [Fact p.Prime] {k₁ k₂ : ℤ} {P Q : ℚ[X]}
    (hP : PolyValGe p k₁ P) (hQ : PolyValGe p k₂ Q) : PolyValGe p (k₁ + k₂) (P * Q) := fun n => by
  rw [coeff_mul]
  exact valGe_sum fun ab _ => valGe_mul (hP ab.1) (hQ ab.2)

lemma polyValGe_pow_zero {p : ℕ} [Fact p.Prime] {P : ℚ[X]} (hP : PolyValGe p 0 P) :
    ∀ m : ℕ, PolyValGe p 0 (P ^ m)
  | 0 => fun n => by
    rw [pow_zero, coeff_one]
    split_ifs
    · exact valGe_nat_zero 1
    · exact valGe_zero _ _
  | m + 1 => by
    rw [pow_succ]
    simpa using polyValGe_mul (polyValGe_pow_zero hP m) hP

lemma polyValGe_sum {p : ℕ} [Fact p.Prime] {ι : Type*} {s : Finset ι} {f : ι → ℚ[X]} {k : ℤ}
    (hf : ∀ i ∈ s, PolyValGe p k (f i)) : PolyValGe p k (∑ i ∈ s, f i) := fun n => by
  rw [finset_sum_coeff]; exact valGe_sum fun i hi => hf i hi n

lemma polyValGe_prod_zero {p : ℕ} [Fact p.Prime] {ι : Type*} {s : Finset ι} {f : ι → ℚ[X]}
    (hf : ∀ i ∈ s, PolyValGe p 0 (f i)) : PolyValGe p 0 (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty]; intro n; rw [coeff_one]; split_ifs
    · exact valGe_nat_zero 1
    · exact valGe_zero _ _
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    simpa using polyValGe_mul (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- **정리 26.4 (순수 유리다항식 $p$-진 Hermite 보간 평가 정리)**:
차수 `< h * Δ`인 다항식 `P : ℚ[X]`가 모든 노드 `i < h`와 모든 `t < Δ`에 대해
`(P.comp (X + C (i : ℚ))).coeff t`의 $p$-진 평가 `≥ M`을 만족하면,
임의의 정수 `x : ℤ`에 대해
`ValGe p (M - (Δ : ℤ) * (h : ℤ) - (Δ : ℤ) * (Nat.log p h : ℤ)) (P.eval (x : ℚ))`! -/
theorem padic_hermite_poly_valGe {p h Δ : ℕ} [Fact p.Prime]
    (hh : 1 ≤ h) (hΔ : 1 ≤ Δ) {M : ℤ} {P : ℚ[X]}
    (hdeg : ∀ k ≥ h * Δ, P.coeff k = 0)
    (htaylor : ∀ (i : Fin h) (t : ℕ), t < Δ →
      ValGe p M ((P.comp (X + C (i.val : ℚ))).coeff t)) :
    ∀ x : ℤ, ValGe p (M - (Δ : ℤ) * (h : ℤ) - (Δ : ℤ) * (Nat.log p h : ℤ)) (P.eval (x : ℚ)) := by
  set e_h : ℕ := Nat.log p h
  -- 각 i : Fin h 에 대해 Lagrange 기저 다항식 L_i(X) = ∏_{j ≠ i} (X - j) / (i - j)
  let denomInt : Fin h → ℤ := fun i => ∏ j ∈ Finset.univ.erase i, ((i.val : ℤ) - (j.val : ℤ))
  have hdenom_ne : ∀ i : Fin h, denomInt i ≠ 0 := fun i =>
    Finset.prod_ne_zero_iff.mpr fun j hj => by
      have hne : j ≠ i := Finset.ne_of_mem_erase hj
      intro h0; exact hne (Fin.ext (by omega))
  -- |denomInt i| = i! * (h - 1 - i)! ∣ (h - 1)! ∣ h! 이므로 v_p(denomInt i) ≤ h!
  have hdenom_val : ∀ i : Fin h, padicValInt p (denomInt i) ≤ h := by
    intro i
    have hdvd : denomInt i ∣ (h.factorial : ℤ) := by
      -- i! * (h - 1 - i)! ∣ (h - 1)! ∣ h!
      have h1 : (denomInt i).natAbs = i.val.factorial * (h - 1 - i.val).factorial := by
        dsimp only [denomInt]
        rw [Int.natAbs_prod]
        -- Finset.univ.erase i 를 j < i 와 i < j 로 분할!
        let lo : Finset (Fin h) := (Finset.univ.erase i).filter (fun j => j.val < i.val)
        let hi : Finset (Fin h) := (Finset.univ.erase i).filter (fun j => ¬ j.val < i.val)
        rw [← Finset.prod_filter_mul_prod_filter_not (Finset.univ.erase i) (fun j => j.val < i.val)]
        congr 1
        · -- ∏_{j < i} |i - j| = i!
          have hbij : ∏ j ∈ lo, ((i.val : ℤ) - (j.val : ℤ)).natAbs =
              ∏ k ∈ Finset.Ico 1 (i.val + 1), k := by
            refine Finset.prod_nbij (fun j => i.val - j.val) ?_ ?_ ?_ ?_
            · intro j hj
              have hlt := (Finset.mem_filter.mp hj).2
              simp only [Finset.mem_Ico]; omega
            · intro j₁ hj₁ j₂ hj₂ heq
              have h1 := (Finset.mem_filter.mp hj₁).2
              have h2 := (Finset.mem_filter.mp hj₂).2
              have hne1 : j₁ ≠ i := Finset.ne_of_mem_erase (Finset.mem_filter.mp hj₁).1
              have hne2 : j₂ ≠ i := Finset.ne_of_mem_erase (Finset.mem_filter.mp hj₂).1
              have hv1 : j₁.val ≠ i.val := fun h => hne1 (Fin.ext h)
              have hv2 : j₂.val ≠ i.val := fun h => hne2 (Fin.ext h)
              dsimp only at heq
              exact Fin.ext (by omega)
            · intro k hk
              simp only [Finset.mem_coe, Finset.mem_Ico] at hk
              have hi_lt := i.isLt
              refine ⟨⟨i.val - k, by omega⟩, ?_, by dsimp only; omega⟩
              dsimp only [lo]; simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, ne_eq, Fin.ext_iff]
              omega
            · intro j hj
              have hlt := (Finset.mem_filter.mp hj).2
              have : ((i.val : ℤ) - (j.val : ℤ)) = ((i.val - j.val : ℕ) : ℤ) := by omega
              rw [this]; exact Int.natAbs_natCast _
          rw [hbij]
          clear hbij lo hi
          induction i.val with
          | zero => simp
          | succ m ihm =>
            rw [show Finset.Ico 1 (m + 1 + 1) = insert (m + 1) (Finset.Ico 1 (m + 1)) by
              ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega]
            rw [Finset.prod_insert (by simp), ihm, Nat.factorial_succ]
        · -- ∏_{j > i} |i - j| = (h - 1 - i)!
          have hbij : ∏ j ∈ hi, ((i.val : ℤ) - (j.val : ℤ)).natAbs =
              ∏ k ∈ Finset.Ico 1 (h - 1 - i.val + 1), k := by
            refine Finset.prod_nbij (fun j => j.val - i.val) ?_ ?_ ?_ ?_
            · intro j hj
              have hne : j ≠ i := Finset.ne_of_mem_erase (Finset.mem_filter.mp hj).1
              have hge : i.val < j.val := by
                have := (Finset.mem_filter.mp hj).2
                have : j.val ≠ i.val := fun h => hne (Fin.ext h)
                omega
              have hjlt := j.isLt
              simp only [Finset.mem_Ico]; omega
            · intro j₁ hj₁ j₂ hj₂ heq
              have h1 := (Finset.mem_filter.mp hj₁).2
              have h2 := (Finset.mem_filter.mp hj₂).2
              have hne1 : j₁ ≠ i := Finset.ne_of_mem_erase (Finset.mem_filter.mp hj₁).1
              have hne2 : j₂ ≠ i := Finset.ne_of_mem_erase (Finset.mem_filter.mp hj₂).1
              have hv1 : j₁.val ≠ i.val := fun h => hne1 (Fin.ext h)
              have hv2 : j₂.val ≠ i.val := fun h => hne2 (Fin.ext h)
              dsimp only at heq
              exact Fin.ext (by omega)
            · intro k hk
              simp only [Finset.mem_coe, Finset.mem_Ico] at hk
              have hi_lt := i.isLt
              refine ⟨⟨i.val + k, by omega⟩, ?_, by dsimp only; omega⟩
              dsimp only [hi]; simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, ne_eq, Fin.ext_iff]
              omega
            · intro j hj
              have hne : j ≠ i := Finset.ne_of_mem_erase (Finset.mem_filter.mp hj).1
              have hge : i.val < j.val := by
                have := (Finset.mem_filter.mp hj).2
                have : j.val ≠ i.val := fun h => hne (Fin.ext h)
                omega
              have : ((i.val : ℤ) - (j.val : ℤ)) = -(((j.val - i.val : ℕ) : ℤ)) := by omega
              rw [this, Int.natAbs_neg]; exact Int.natAbs_natCast _
          rw [hbij]
          clear hbij lo hi
          generalize h - 1 - i.val = m
          induction m with
          | zero => simp
          | succ m ihm =>
            rw [show Finset.Ico 1 (m + 1 + 1) = insert (m + 1) (Finset.Ico 1 (m + 1)) by
              ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega]
            rw [Finset.prod_insert (by simp), ihm, Nat.factorial_succ]
      have h2 : i.val.factorial * (h - 1 - i.val).factorial ∣ (h - 1).factorial := by
        have := Nat.choose_mul_factorial_mul_factorial (show i.val ≤ h - 1 by have := i.isLt; omega)
        exact ⟨(h - 1).choose i.val, by linarith only [this]⟩
      have h3 : (h - 1).factorial ∣ h.factorial := Nat.factorial_dvd_factorial (Nat.sub_le h 1)
      have hnat : (denomInt i).natAbs ∣ h.factorial := by rw [h1]; exact dvd_trans h2 h3
      exact Int.natAbs_dvd.mp (Int.ofNat_dvd.mpr hnat)
    have hnat_dvd : (denomInt i).natAbs ∣ h.factorial := by
      exact Int.ofNat_dvd.mp (Int.natAbs_dvd.mpr hdvd)
    rw [padicValInt]
    exact le_trans (mult_le_of_dvd (Nat.factorial_ne_zero h) hnat_dvd)
      (padicVal_factorial_le (p := p) h)
  -- 각 i 에 대해 L_i(X) 와 A_i(y) = L_i(i + y)^Δ 정의!
  let L_poly : Fin h → ℚ[X] := fun i =>
    ∏ j ∈ Finset.univ.erase i, (X - C (j.val : ℚ)) * C (((i.val : ℤ) - (j.val : ℤ) : ℚ)⁻¹)
  -- L_i(i + y) = ∏_{j ≠ i} (1 + y / (i - j))!
  -- 스케일 변수 u = y / p^{e_h} 로 치환한 다항식 A_scaled(u) = ∏_{j ≠ i} (1 + (p^{e_h} / (i - j)) * u)^Δ!
  let A_scaled : Fin h → ℚ[X] := fun i =>
    (∏ j ∈ Finset.univ.erase i,
      (1 + C (((p : ℚ) ^ e_h) / (((i.val : ℤ) - (j.val : ℤ) : ℤ) : ℚ)) * X)) ^ Δ
  have hA_val0 : ∀ i : Fin h, PolyValGe p 0 (A_scaled i) := by
    intro i
    refine polyValGe_pow_zero (polyValGe_prod_zero fun j hj => ?_) Δ
    have hne : j ≠ i := Finset.ne_of_mem_erase hj
    have hd_ne : ((i.val : ℤ) - (j.val : ℤ)) ≠ 0 := fun h0 => hne (Fin.ext (by omega))
    have hd_lt : ((i.val : ℤ) - (j.val : ℤ)).natAbs < h := by
      have hi := i.isLt; have hj' := j.isLt; omega
    have hvd_le : padicValInt p ((i.val : ℤ) - (j.val : ℤ)) ≤ e_h := by
      rw [padicValInt]
      have hpos : 0 < ((i.val : ℤ) - (j.val : ℤ)).natAbs := Int.natAbs_pos.mpr hd_ne
      have hpow_le : p ^ multiplicity p ((i.val : ℤ) - (j.val : ℤ)).natAbs ≤ h :=
        le_trans (Nat.le_of_dvd hpos (pow_multiplicity_dvd _ _)) hd_lt.le
      exact Nat.le_log_of_pow_le (Fact.out : p.Prime).one_lt hpow_le
    have hcoeff0 : ValGe p 0 (((p : ℚ) ^ e_h) / (((i.val : ℤ) - (j.val : ℤ) : ℤ) : ℚ)) := by
      have hp_val : ValGe p (e_h : ℤ) ((p : ℚ) ^ e_h) := by
        have hp1 : ValGe p 1 (p : ℚ) := by
          right; rw [padicValRat.self (Fact.out : p.Prime).one_lt]
        simpa using valGe_pow hp1 e_h
      refine valGe_mono ?_ (valGe_div_int (p := p) hd_ne hp_val)
      omega
    intro n
    rw [coeff_add, coeff_one, coeff_C_mul, coeff_X]
    refine valGe_add ?_ ?_
    · split_ifs
      · exact valGe_nat_zero 1
      · exact valGe_zero _ _
    · split_ifs
      · simpa using hcoeff0
      · simp [valGe_zero]
  have hA_coeff0 : ∀ i : Fin h, (A_scaled i).coeff 0 = 1 := by
    intro i
    rw [coeff_zero_eq_eval_zero]
    dsimp only [A_scaled]
    rw [eval_pow, eval_finset_prod]
    have : ∏ j ∈ Finset.univ.erase i,
        (1 + C ((p : ℚ) ^ e_h / (((i.val : ℤ) - (j.val : ℤ) : ℤ) : ℚ)) * X).eval 0 = 1 := by
      refine Finset.prod_eq_one fun j _ => by simp
    rw [this, one_pow]
  -- R_i(u) := 1 - A_scaled i (상수항 0, 계수 모두 ValGe p 0), B_scaled i := ∑_{k < Δ} R_i(u)^k!
  let R_scaled : Fin h → ℚ[X] := fun i => 1 - A_scaled i
  let B_scaled : Fin h → ℚ[X] := fun i => ∑ k ∈ Finset.range Δ, (R_scaled i) ^ k
  have hR_coeff0 : ∀ i : Fin h, (R_scaled i).coeff 0 = 0 := fun i => by
    dsimp only [R_scaled]; simp [hA_coeff0 i]
  have hR_val0 : ∀ i : Fin h, PolyValGe p 0 (R_scaled i) := fun i =>
    polyValGe_sub (fun n => by rw [coeff_one]; split_ifs <;> [exact valGe_nat_zero 1; exact valGe_zero _ _])
      (hA_val0 i)
  have hB_val0 : ∀ i : Fin h, PolyValGe p 0 (B_scaled i) := fun i =>
    polyValGe_sum fun k _ => polyValGe_pow_zero (hR_val0 i) k
  -- X^Δ ∣ A_scaled i * B_scaled i - 1!
  have hAB_mod : ∀ (i : Fin h) (k : ℕ), k < Δ → (A_scaled i * B_scaled i - 1).coeff k = 0 := by
    intro i k hk
    have hgeom : A_scaled i * B_scaled i - 1 = -(R_scaled i) ^ Δ := by
      have h1 : A_scaled i = 1 - R_scaled i := by dsimp [R_scaled]; ring
      rw [h1]
      dsimp only [B_scaled]
      have hg := geom_sum_mul (R_scaled i) Δ
      -- (∑ R^k) * (R - 1) = R^Δ - 1 ⇒ (1 - R) * (∑ R^k) - 1 = -R^Δ!
      have h2 : (1 - R_scaled i) * ∑ j ∈ Finset.range Δ, (R_scaled i) ^ j =
          -((∑ j ∈ Finset.range Δ, (R_scaled i) ^ j) * (R_scaled i - 1)) := by ring
      rw [h2, hg]; ring
    rw [hgeom, coeff_neg]
    suffices hpow0 : ∀ (m r : ℕ), r < m → ((R_scaled i) ^ m).coeff r = 0 by
      rw [hpow0 Δ k hk, neg_zero]
    intro m
    induction m with
    | zero => intro r hr; omega
    | succ m ih =>
      intro r hr
      rw [pow_succ, coeff_mul]
      refine Finset.sum_eq_zero fun ab hab => ?_
      have hsum : ab.1 + ab.2 = r := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
      by_cases hb0 : ab.2 = 0
      · rw [hb0, hR_coeff0 i, mul_zero]
      · rw [ih ab.1 (by omega), zero_mul]
  -- 이제 스케일 복원: B_i(y) = (B_scaled i).comp (C ((p^e_h)⁻¹) * X),
  -- T_i_shift(y) = trunc_Δ ((P.comp (X + C i)) * B_i(y)), T_i(X) = T_i_shift(X - C i)!
  let sInv : ℚ := ((p : ℚ) ^ e_h)⁻¹
  have hsInv_ne : (p : ℚ) ^ e_h ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
  let B_poly : Fin h → ℚ[X] := fun i => (B_scaled i).comp (C sInv * X)
  let T_shift : Fin h → ℚ[X] := fun i =>
    ∑ r ∈ Finset.range Δ, C (((P.comp (X + C (i.val : ℚ))) * B_poly i).coeff r) * X ^ r
  let T_poly : Fin h → ℚ[X] := fun i => (T_shift i).comp (X - C (i.val : ℚ))
  let Q_poly : ℚ[X] := ∑ i : Fin h, (L_poly i) ^ Δ * T_poly i
  -- (A) 항등식: Q_poly = P!
  have hQ_eq_P : Q_poly = P := by
    -- 1) deg(Q_poly - P) < h * Δ (계수 k ≥ h * Δ 가 0)
    have hdeg_Q : ∀ k ≥ h * Δ, Q_poly.coeff k = 0 := by
      intro k hk
      dsimp only [Q_poly]
      rw [finset_sum_coeff]
      refine Finset.sum_eq_zero fun i _ => ?_
      have hdeg_L : (L_poly i).natDegree ≤ h - 1 := by
        dsimp only [L_poly]
        have hsum_le : ∑ j ∈ Finset.univ.erase i,
            ((X - C (j.val : ℚ)) * C (((i.val : ℤ) - (j.val : ℤ) : ℚ)⁻¹)).natDegree ≤
            ∑ _j ∈ Finset.univ.erase i, 1 := Finset.sum_le_sum fun j _ => by
          have h1 := natDegree_mul_le (p := X - C (j.val : ℚ))
            (q := C (((i.val : ℤ) - (j.val : ℤ) : ℚ)⁻¹))
          rw [natDegree_C, add_zero] at h1
          exact le_trans h1 (natDegree_X_sub_C_le _)
        calc (∏ j ∈ Finset.univ.erase i, (X - C (j.val : ℚ)) * C (((i.val : ℤ) - (j.val : ℤ) : ℚ)⁻¹)).natDegree
            ≤ ∑ j ∈ Finset.univ.erase i, ((X - C (j.val : ℚ)) * C (((i.val : ℤ) - (j.val : ℤ) : ℚ)⁻¹)).natDegree :=
              natDegree_prod_le _ _
          _ ≤ ∑ _j ∈ Finset.univ.erase i, 1 := hsum_le
          _ = h - 1 := by
              rw [Finset.sum_const, smul_eq_mul, mul_one,
                  Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
      have hdeg_T : (T_poly i).natDegree ≤ Δ - 1 := by
        dsimp only [T_poly, T_shift]
        calc ((∑ r ∈ Finset.range Δ, C (((P.comp (X + C (i.val : ℚ))) * B_poly i).coeff r) * X ^ r).comp
                (X - C (i.val : ℚ))).natDegree
            ≤ (∑ r ∈ Finset.range Δ, C (((P.comp (X + C (i.val : ℚ))) * B_poly i).coeff r) * X ^ r).natDegree *
              (X - C (i.val : ℚ)).natDegree := natDegree_comp_le
          _ ≤ (Δ - 1) * 1 := by
              apply Nat.mul_le_mul _ (natDegree_X_sub_C_le _)
              refine natDegree_sum_le_of_forall_le _ _ fun r hr => ?_
              have hrΔ : r < Δ := Finset.mem_range.mp hr
              exact le_trans (natDegree_C_mul_X_pow_le _ _) (by omega)
          _ = Δ - 1 := mul_one _
      apply coeff_eq_zero_of_natDegree_lt
      have h1 : ((L_poly i) ^ Δ * T_poly i).natDegree ≤ ((L_poly i) ^ Δ).natDegree + (T_poly i).natDegree :=
        natDegree_mul_le
      have h2 : ((L_poly i) ^ Δ).natDegree ≤ Δ * (L_poly i).natDegree := natDegree_pow_le
      have h3 : Δ * (L_poly i).natDegree ≤ Δ * (h - 1) := Nat.mul_le_mul_left Δ hdeg_L
      have h4 : Δ * (h - 1) + (Δ - 1) = h * Δ - 1 := by
        cases h with
        | zero => omega
        | succ h' =>
          cases Δ with
          | zero => omega
          | succ Δ' =>
            have hmul : (Δ' + 1) * h' + (Δ' + 1) = (h' + 1) * (Δ' + 1) := by ring
            simp only [Nat.add_sub_cancel]; omega
      have h1pos : 1 ≤ h * Δ := Nat.mul_pos hh hΔ
      omega
    -- 2) 각 i : Fin h 에 대해 (X - C i)^Δ ∣ (Q_poly - P)!
    have hdvd_i : ∀ i : Fin h, (X - C (i.val : ℚ)) ^ Δ ∣ (Q_poly - P) := by
      intro i
      -- X^Δ ∣ ((Q_poly - P).comp (X + C i)) 를 보이면 comp (X - C i) 로 즉시 끝!
      suffices hshift : X ^ Δ ∣ (Q_poly - P).comp (X + C (i.val : ℚ)) by
        rcases hshift with ⟨R, hR⟩
        refine ⟨R.comp (X - C (i.val : ℚ)), ?_⟩
        have hcomp := congrArg (fun f => f.comp (X - C (i.val : ℚ))) hR
        simp only [comp_assoc, add_comp, X_comp, C_comp, sub_add_cancel, comp_X, mul_comp, pow_comp] at hcomp
        exact hcomp
      rw [X_pow_dvd_iff]
      intro r hr
      rw [sub_comp, coeff_sub]
      dsimp only [Q_poly]
      rw [sum_comp, finset_sum_coeff]
      -- j ≠ i 항은 (X + C i - C j)^Δ 가 아니라 (X + C i - C i)^Δ = X^Δ 가 factor 로 들어 있어 r < Δ 계수 0!
      have hother : ∀ j ∈ Finset.univ, j ≠ i →
          (((L_poly j) ^ Δ * T_poly j).comp (X + C (i.val : ℚ))).coeff r = 0 := by
        intro j _ hji
        have hi_mem : i ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hji.symm, Finset.mem_univ _⟩
        have hL_dvd : (X - C (i.val : ℚ)) ∣ L_poly j := by
          dsimp only [L_poly]
          rw [← Finset.mul_prod_erase _ _ hi_mem]
          exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
        have hpow_dvd : (X - C (i.val : ℚ)) ^ Δ ∣ (L_poly j) ^ Δ * T_poly j :=
          dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hL_dvd Δ) _
        rcases hpow_dvd with ⟨R, hR⟩
        rw [hR, mul_comp, pow_comp, sub_comp, X_comp, C_comp, add_sub_cancel_right]
        exact (X_pow_dvd_iff.mp (dvd_mul_right (X ^ Δ) _)) r hr
      rw [Finset.sum_eq_single i hother (fun h => absurd (Finset.mem_univ i) h)]
      -- 이제 i 항: ((L_poly i)^Δ).comp(X + C i) = (A_scaled i).comp (C sInv * X) 이고,
      -- (T_poly i).comp(X + C i) = T_shift i!
      have hLA : ((L_poly i) ^ Δ).comp (X + C (i.val : ℚ)) = (A_scaled i).comp (C sInv * X) := by
        dsimp only [L_poly, A_scaled]
        rw [pow_comp, pow_comp, prod_comp, prod_comp]
        congr 1
        refine Finset.prod_congr rfl fun j hj => ?_
        have hne : j ≠ i := Finset.ne_of_mem_erase hj
        have hd_ne : (((i.val : ℤ) - (j.val : ℤ) : ℤ) : ℚ) ≠ 0 :=
          Int.cast_ne_zero.mpr fun h0 => hne (Fin.ext (by omega))
        simp only [mul_comp, sub_comp, add_comp, X_comp, C_comp, one_comp]
        have h1 : (X + C (i.val : ℚ) - C (j.val : ℚ)) * C (((i.val : ℤ) - (j.val : ℤ) : ℚ)⁻¹) =
            1 + C ((((i.val : ℤ) - (j.val : ℤ) : ℤ) : ℚ)⁻¹) * X := by
          have hc : (C (i.val : ℚ) - C (j.val : ℚ)) * C (((i.val : ℤ) - (j.val : ℤ) : ℚ)⁻¹) = 1 := by
            rw [← map_sub, ← map_mul]
            have hinv : ((i.val : ℚ) - (j.val : ℚ)) * (((i.val : ℤ) - (j.val : ℤ) : ℚ)⁻¹) = 1 := by
              push_cast; exact mul_inv_cancel₀ (by push_cast at hd_ne; exact hd_ne)
            rw [hinv, map_one]
          calc (X + C (i.val : ℚ) - C (j.val : ℚ)) * C (((i.val : ℤ) - (j.val : ℤ) : ℚ)⁻¹)
              = (C (i.val : ℚ) - C (j.val : ℚ)) * C (((i.val : ℤ) - (j.val : ℤ) : ℚ)⁻¹) +
                C (((i.val : ℤ) - (j.val : ℤ) : ℚ)⁻¹) * X := by ring
            _ = 1 + C ((((i.val : ℤ) - (j.val : ℤ) : ℤ) : ℚ)⁻¹) * X := by rw [hc]; push_cast; rfl
        rw [h1]
        congr 1
        rw [← mul_assoc, ← map_mul]
        congr 2
        dsimp only [sInv]
        field_simp [hsInv_ne, hd_ne]
      have hT_comp : (T_poly i).comp (X + C (i.val : ℚ)) = T_shift i := by
        dsimp only [T_poly]
        rw [comp_assoc, sub_comp, X_comp, C_comp, add_sub_cancel_right, comp_X]
      rw [mul_comp, hLA, hT_comp]
      -- A_i(y) * T_shift(y) ≡ A_i(y) * (P(i+y) * B_i(y)) = P(i+y) * (A_i(y) * B_i(y)) ≡ P(i+y) (mod y^Δ)!
      have hAB_y : ∀ k < Δ, (((A_scaled i).comp (C sInv * X)) * B_poly i - 1).coeff k = 0 := by
        intro k hk
        dsimp only [B_poly]
        rw [← mul_comp, ← one_comp (p := C sInv * X), ← sub_comp]
        have hcomp_scale : ∀ (F : ℚ[X]) (k : ℕ), (F.comp (C sInv * X)).coeff k = F.coeff k * sInv ^ k := by
          intro F k
          induction F using Polynomial.induction_on' with
          | add p q hp hq => rw [add_comp, coeff_add, coeff_add, hp, hq]; ring
          | monomial m a =>
            rw [← C_mul_X_pow_eq_monomial, mul_comp, C_comp, pow_comp, X_comp, mul_pow, ← C_pow,
                ← mul_assoc, ← map_mul, coeff_C_mul, coeff_X_pow, coeff_C_mul, coeff_X_pow]
            split_ifs with hmk
            · subst hmk; ring
            · simp
        rw [hcomp_scale, hAB_mod i k hk, zero_mul]
      have hT_eq : ∀ k < Δ, (T_shift i).coeff k = ((P.comp (X + C (i.val : ℚ))) * B_poly i).coeff k := by
        intro k hk
        dsimp only [T_shift]
        rw [finset_sum_coeff]
        rw [Finset.sum_eq_single k]
        · simp [coeff_C_mul, coeff_X_pow]
        · intro j _ hne; simp [coeff_C_mul, coeff_X_pow, Ne.symm hne]
        · intro h; exact absurd (Finset.mem_range.mpr hk) h
      have hstep1 : (((A_scaled i).comp (C sInv * X)) * T_shift i).coeff r =
          (((A_scaled i).comp (C sInv * X)) * ((P.comp (X + C (i.val : ℚ))) * B_poly i)).coeff r := by
        rw [coeff_mul, coeff_mul]
        refine Finset.sum_congr rfl fun ab hab => ?_
        have hsum : ab.1 + ab.2 = r := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
        rw [hT_eq ab.2 (by omega)]
      rw [hstep1]
      have hstep2 : (((A_scaled i).comp (C sInv * X)) * ((P.comp (X + C (i.val : ℚ))) * B_poly i) -
          P.comp (X + C (i.val : ℚ))).coeff r = 0 := by
        have hrew : ((A_scaled i).comp (C sInv * X)) * ((P.comp (X + C (i.val : ℚ))) * B_poly i) -
            P.comp (X + C (i.val : ℚ)) =
            (P.comp (X + C (i.val : ℚ))) * (((A_scaled i).comp (C sInv * X)) * B_poly i - 1) := by ring
        rw [hrew, coeff_mul]
        refine Finset.sum_eq_zero fun ab hab => ?_
        have hsum : ab.1 + ab.2 = r := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
        rw [hAB_y ab.2 (by omega), mul_zero]
      rw [coeff_sub] at hstep2
      exact hstep2
    -- 3) 서로소인 (X - C i)^Δ 들의 곱이 Q_poly - P 를 나누므로 Q_poly - P = 0!
    have hprod_dvd : (∏ i : Fin h, (X - C (i.val : ℚ)) ^ Δ) ∣ (Q_poly - P) := by
      refine Finset.prod_dvd_of_coprime ?_ fun i _ => hdvd_i i
      intro i _ j _ hij
      have hcop1 : IsCoprime (X - C (i.val : ℚ)) (X - C (j.val : ℚ)) := by
        have hdiff : ((j.val : ℚ) - (i.val : ℚ)) ≠ 0 := by
          intro h0; exact hij (Fin.ext (by exact_mod_cast (sub_eq_zero.mp h0).symm))
        refine ⟨C (((j.val : ℚ) - (i.val : ℚ))⁻¹), -C (((j.val : ℚ) - (i.val : ℚ))⁻¹), ?_⟩
        calc C (((j.val : ℚ) - (i.val : ℚ))⁻¹) * (X - C (i.val : ℚ)) +
              -C (((j.val : ℚ) - (i.val : ℚ))⁻¹) * (X - C (j.val : ℚ))
            = C (((j.val : ℚ) - (i.val : ℚ))⁻¹) * C ((j.val : ℚ) - (i.val : ℚ)) := by rw [map_sub]; ring
          _ = 1 := by rw [← map_mul, inv_mul_cancel₀ hdiff, map_one]
      exact hcop1.pow_left.pow_right
    by_contra hne
    have hsub_ne : Q_poly - P ≠ 0 := sub_ne_zero.mpr hne
    have hdeg_prod : (∏ i : Fin h, (X - C (i.val : ℚ)) ^ Δ).natDegree = h * Δ := by
      rw [natDegree_prod_of_monic _ _ fun i _ => (monic_X_sub_C _).pow Δ]
      have : ∀ i : Fin h, ((X - C (i.val : ℚ)) ^ Δ).natDegree = Δ := fun i => by
        rw [natDegree_pow, natDegree_X_sub_C, mul_one]
      simp only [this, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    have hdeg_le : h * Δ ≤ (Q_poly - P).natDegree := by
      rw [← hdeg_prod]; exact natDegree_le_of_dvd hprod_dvd hsub_ne
    have hlead_zero : (Q_poly - P).coeff (Q_poly - P).natDegree = 0 := by
      rw [coeff_sub, hdeg_Q _ hdeg_le, hdeg _ hdeg_le, sub_self]
    exact leadingCoeff_ne_zero.mpr hsub_ne hlead_zero
  -- (B) 이제 임의의 x : ℤ 에 대해 P.eval x = Q_poly.eval x 의 p-진 평가 하계 계산!
  intro x
  rw [← hQ_eq_P]
  dsimp only [Q_poly]
  rw [eval_finset_sum]
  refine valGe_sum fun i _ => ?_
  rw [eval_mul, eval_pow]
  -- 1) L_poly i .eval x ^ Δ : 분자는 정수, 분모는 denomInt i ⇒ ValGe p (-(Δ * h))!
  have hL_val : ValGe p (-((Δ : ℤ) * (h : ℤ))) (((L_poly i).eval (x : ℚ)) ^ Δ) := by
    have hL_ev : (L_poly i).eval (x : ℚ) =
        ((∏ j ∈ Finset.univ.erase i, (x - (j.val : ℤ)) : ℤ) : ℚ) / ((denomInt i : ℤ) : ℚ) := by
      dsimp only [L_poly, denomInt]
      rw [eval_finset_prod, Int.cast_prod, Int.cast_prod, ← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl fun j _ => ?_
      simp [eval_mul, eval_sub, eval_X, eval_C, div_eq_mul_inv]
    have h1 := valGe_div_int (p := p) (hdenom_ne i)
      (valGe_int_zero (p := p) (∏ j ∈ Finset.univ.erase i, (x - (j.val : ℤ))))
    have h2 : ValGe p (-(h : ℤ)) ((L_poly i).eval (x : ℚ)) := by
      rw [hL_ev]
      have hv := hdenom_val i
      refine valGe_mono ?_ h1
      omega
    have h3 := valGe_pow h2 Δ
    exact valGe_mono (show -((Δ : ℤ) * (h : ℤ)) ≤ (Δ : ℤ) * (-(h : ℤ)) by rw [mul_neg]) h3
  -- 2) T_poly i .eval x = T_shift i .eval (x - i) : 각 계수 r < Δ 가 ValGe p (M - Δ * e_h)!
  have hT_val : ValGe p (M - (Δ : ℤ) * (e_h : ℤ)) ((T_poly i).eval (x : ℚ)) := by
    dsimp only [T_poly, T_shift]
    rw [eval_comp, eval_finset_sum]
    refine valGe_sum fun r hr => ?_
    have hrΔ : r < Δ := Finset.mem_range.mp hr
    rw [eval_mul, eval_C, eval_pow, eval_X]
    have hx_int : ValGe p 0 ((((x - (i.val : ℤ) : ℤ) : ℚ)) ^ r) := by
      simpa using valGe_pow (valGe_int_zero (p := p) (x - (i.val : ℤ))) r
    have hev_x : (X - C (i.val : ℚ)).eval (x : ℚ) = ((x - (i.val : ℤ) : ℤ) : ℚ) := by
      simp [eval_sub, eval_X]
    rw [hev_x]
    -- coeff r of (P(i+y) * B_poly i) = ∑_{t + u = r} (P(i+y).coeff t) * (B_scaled i .coeff u) * sInv^u!
    have hcoeff_r : ValGe p (M - (Δ : ℤ) * (e_h : ℤ)) (((P.comp (X + C (i.val : ℚ))) * B_poly i).coeff r) := by
      rw [coeff_mul]
      refine valGe_sum fun tu htu => ?_
      have hsum : tu.1 + tu.2 = r := Finset.HasAntidiagonal.mem_antidiagonal.mp htu
      have ht_val := htaylor i tu.1 (by omega)
      have hB_tu : ValGe p (-((tu.2 : ℤ) * (e_h : ℤ))) ((B_poly i).coeff tu.2) := by
        dsimp only [B_poly]
        have hcomp_scale : ∀ (F : ℚ[X]) (k : ℕ), (F.comp (C sInv * X)).coeff k = F.coeff k * sInv ^ k := by
          intro F k
          induction F using Polynomial.induction_on' with
          | add p q hp hq => rw [add_comp, coeff_add, coeff_add, hp, hq]; ring
          | monomial m a =>
            rw [← C_mul_X_pow_eq_monomial, mul_comp, C_comp, pow_comp, X_comp, mul_pow, ← C_pow,
                ← mul_assoc, ← map_mul, coeff_C_mul, coeff_X_pow, coeff_C_mul, coeff_X_pow]
            split_ifs with hmk
            · subst hmk; ring
            · simp
        rw [hcomp_scale]
        have hBs0 := hB_val0 i tu.2
        dsimp only [sInv]
        rw [inv_pow, ← div_eq_mul_inv, ← pow_mul]
        have hdiv := valGe_div_nat (p := p) (m := p ^ (e_h * tu.2))
          (pow_ne_zero (e_h * tu.2) (Fact.out : p.Prime).ne_zero) hBs0
        have hvp_pow : multiplicity p (p ^ (e_h * tu.2)) = e_h * tu.2 :=
          multiplicity_pow_self (Fact.out : p.Prime).ne_zero (Fact.out : p.Prime).not_isUnit _
        rw [hvp_pow] at hdiv
        push_cast at hdiv
        refine valGe_mono ?_ hdiv
        nlinarith
      refine valGe_mono ?_ (valGe_mul ht_val hB_tu)
      have hle : (tu.2 : ℤ) ≤ (Δ : ℤ) := by omega
      have he0 : (0 : ℤ) ≤ (e_h : ℤ) := Nat.cast_nonneg _
      nlinarith only [hle, he0]
    simpa using valGe_mul hcoeff_r hx_int
  refine valGe_mono ?_ (valGe_mul hL_val hT_val)
  omega

/-- 유리수 버전 `sum_pow_vanish`: 모든 `|r| ≤ M`에 대해 `∑ w_lam * ∏ v_lam^{r_j} = 0`이면
`s + |m| ≤ M`일 때 `∑ w_lam * (∏ v_lam^{m_j}) * (∑ v_lam)^s = 0`! -/
lemma sum_pow_vanish_rat {ι : Type*} {d : ℕ} (S : Finset ι)
    (w : ι → ℚ) (v : ι → Fin d → ℚ) (M : ℕ)
    (hvan : ∀ r : Fin d → ℕ, (∑ j : Fin d, r j) ≤ M →
      ∑ x ∈ S, w x * ∏ j : Fin d, (v x j) ^ (r j) = 0) :
    ∀ (s : ℕ) (m : Fin d → ℕ), s + (∑ j : Fin d, m j) ≤ M →
      ∑ x ∈ S, w x * (∏ j : Fin d, (v x j) ^ (m j)) * (∑ j : Fin d, v x j) ^ s = 0 := by
  intro s
  induction s with
  | zero =>
    intro m hm
    simpa using hvan m (by omega)
  | succ s ih =>
    intro m hm
    have hsplit : ∑ x ∈ S, w x * (∏ j : Fin d, (v x j) ^ (m j)) * (∑ j : Fin d, v x j) ^ (s + 1) =
        ∑ k : Fin d, ∑ x ∈ S,
          w x * (∏ j : Fin d, (v x j) ^ (Function.update m k (m k + 1) j)) *
            (∑ j : Fin d, v x j) ^ s := by
      have hterm : ∀ x ∈ S,
          w x * (∏ j : Fin d, (v x j) ^ (m j)) * (∑ j : Fin d, v x j) ^ (s + 1) =
          ∑ k : Fin d,
            w x * (∏ j : Fin d, (v x j) ^ (Function.update m k (m k + 1) j)) *
              (∑ j : Fin d, v x j) ^ s := by
        intro x _
        rw [pow_succ, ← mul_assoc, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        have hprod : (∏ j : Fin d, (v x j) ^ (Function.update m k (m k + 1) j)) =
            (∏ j : Fin d, (v x j) ^ (m j)) * v x k := by
          rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k),
              ← Finset.mul_prod_erase _ _ (Finset.mem_univ k)]
          simp only [Function.update_self, pow_succ]
          have hrest : ∏ j ∈ Finset.univ.erase k, (v x j) ^ (Function.update m k (m k + 1) j) =
              ∏ j ∈ Finset.univ.erase k, (v x j) ^ (m j) :=
            Finset.prod_congr rfl fun j hj => by
              rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
          rw [hrest]; ring
        rw [hprod]; ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
    rw [hsplit]
    refine Finset.sum_eq_zero fun k _ => ih (Function.update m k (m k + 1)) ?_
    have hsum_upd : ∑ j : Fin d, Function.update m k (m k + 1) j = (∑ j : Fin d, m j) + 1 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k),
          ← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
      simp only [Function.update_self]
      have hrest : ∑ j ∈ Finset.univ.erase k, Function.update m k (m k + 1) j =
          ∑ j ∈ Finset.univ.erase k, m j :=
        Finset.sum_congr rfl fun j hj => by
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
      rw [hrest]; omega
    omega

open Finset

/-- **정리 25A.1 (정수 Siegel 보조정리)**:
`E × N` 정수 행렬 `A` (`1 ≤ E`, `2 * E ≤ N`, `∀ i j, |A i j| ≤ M`, `1 ≤ M`)에 대해
`∃ p : Fin N → ℤ, (∃ j, p j ≠ 0) ∧ (∀ j, |p j| ≤ 2 * N * M) ∧ (∀ i, ∑ j, A i j * p j = 0)`. -/
theorem siegel_lemma_int {E N : ℕ} (A : Fin E → Fin N → ℤ) {M : ℕ}
    (hE : 1 ≤ E) (hEN : 2 * E ≤ N) (hM : 1 ≤ M)
    (hA : ∀ i j, |A i j| ≤ (M : ℤ)) :
    ∃ p : Fin N → ℤ, (∃ j, p j ≠ 0) ∧ (∀ j, |p j| ≤ (2 * N * M : ℤ)) ∧
      (∀ i, ∑ j : Fin N, A i j * p j = 0) := by
  have hN_pos : 1 ≤ N := by omega
  set H : ℕ := 2 * N * M
  have hH_pos : 1 ≤ H := by
    have : 1 ≤ N * M := Nat.mul_pos hN_pos hM
    dsimp [H]; nlinarith
  set Bsum : ℕ := N * H * M
  -- 각 행의 합은 [-Bsum, Bsum] 에 속하므로 쉬프트 + Bsum 하여 Fin (2 * Bsum + 1) 로 보낸다
  have hsum_bound : ∀ (x : Fin N → Fin (H + 1)) (i : Fin E),
      |∑ j : Fin N, A i j * ((x j).val : ℤ)| ≤ (Bsum : ℤ) := by
    intro x i
    calc
      |∑ j : Fin N, A i j * ((x j).val : ℤ)|
          ≤ ∑ j : Fin N, |A i j * ((x j).val : ℤ)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : Fin N, ((M : ℤ) * (H : ℤ)) := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℤ) (x j).val)]
          have hx_le : ((x j).val : ℤ) ≤ (H : ℤ) := by exact_mod_cast Nat.lt_succ_iff.mp (x j).isLt
          exact mul_le_mul (hA i j) hx_le (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      _ = (N : ℤ) * ((M : ℤ) * (H : ℤ)) := by
          simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      _ = (Bsum : ℤ) := by dsimp [Bsum]; ring
  let Φ : (Fin N → Fin (H + 1)) → (Fin E → Fin (2 * Bsum + 1)) := fun x i =>
    ⟨((∑ j : Fin N, A i j * ((x j).val : ℤ)) + (Bsum : ℤ)).toNat, by
      have hb := hsum_bound x i
      have hlo : 0 ≤ (∑ j : Fin N, A i j * ((x j).val : ℤ)) + (Bsum : ℤ) := by
        linarith [neg_abs_le (∑ j : Fin N, A i j * ((x j).val : ℤ))]
      have hhi : (∑ j : Fin N, A i j * ((x j).val : ℤ)) + (Bsum : ℤ) ≤ (2 * Bsum : ℤ) := by
        linarith [le_abs_self (∑ j : Fin N, A i j * ((x j).val : ℤ))]
      omega⟩
  have hcard_lt : Fintype.card (Fin E → Fin (2 * Bsum + 1)) <
      Fintype.card (Fin N → Fin (H + 1)) := by
    simp only [Fintype.card_pi, Fintype.card_fin, Finset.prod_const, Finset.card_univ]
    have hbase : 2 * Bsum + 1 < (H + 1) ^ 2 := by
      have heq : 2 * Bsum = H * H := by dsimp [Bsum, H]; ring
      nlinarith only [heq, hH_pos]
    calc
      (2 * Bsum + 1) ^ E < ((H + 1) ^ 2) ^ E := Nat.pow_lt_pow_left hbase (by omega)
      _ = (H + 1) ^ (2 * E) := by rw [← pow_mul]
      _ ≤ (H + 1) ^ N := Nat.pow_le_pow_right (by omega) hEN
  rcases Fintype.exists_ne_map_eq_of_card_lt Φ hcard_lt with ⟨x, y, hxy_ne, hΦ_eq⟩
  refine ⟨fun j => ((x j).val : ℤ) - ((y j).val : ℤ), ?_, ?_, ?_⟩
  · by_contra hall
    push Not at hall
    apply hxy_ne
    funext j
    have hj := hall j
    exact Fin.ext (by omega)
  · intro j
    have hx : ((x j).val : ℤ) ≤ (H : ℤ) := by exact_mod_cast Nat.lt_succ_iff.mp (x j).isLt
    have hy : ((y j).val : ℤ) ≤ (H : ℤ) := by exact_mod_cast Nat.lt_succ_iff.mp (y j).isLt
    have hH_eq : (H : ℤ) = (2 * N * M : ℤ) := by dsimp [H]
    rw [abs_le]
    constructor <;> linarith [Nat.cast_nonneg (α := ℤ) (x j).val, Nat.cast_nonneg (α := ℤ) (y j).val]
  · intro i
    have hi : (Φ x i).val = (Φ y i).val := congrArg (fun f => (f i).val) hΦ_eq
    dsimp only [Φ] at hi
    have hbx := hsum_bound x i
    have hby := hsum_bound y i
    have hnnx : 0 ≤ (∑ j : Fin N, A i j * ((x j).val : ℤ)) + (Bsum : ℤ) := by
      linarith [neg_abs_le (∑ j : Fin N, A i j * ((x j).val : ℤ))]
    have hnny : 0 ≤ (∑ j : Fin N, A i j * ((y j).val : ℤ)) + (Bsum : ℤ) := by
      linarith [neg_abs_le (∑ j : Fin N, A i j * ((y j).val : ℤ))]
    have hsum_eq : ∑ j : Fin N, A i j * ((x j).val : ℤ) =
        ∑ j : Fin N, A i j * ((y j).val : ℤ) := by omega
    calc
      ∑ j : Fin N, A i j * (((x j).val : ℤ) - ((y j).val : ℤ))
          = (∑ j : Fin N, A i j * ((x j).val : ℤ)) -
            (∑ j : Fin N, A i j * ((y j).val : ℤ)) := by
              rw [← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun j _ => by ring
      _ = 0 := sub_eq_zero.mpr hsum_eq

end SmoothConvergents.Fixed

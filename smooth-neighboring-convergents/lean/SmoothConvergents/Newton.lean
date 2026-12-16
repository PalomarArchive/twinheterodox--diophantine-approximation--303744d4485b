module

public import SmoothConvergents.JetSize

@[expose] public section
noncomputable section
namespace SmoothConvergents.Fixed
open Finset Polynomial


def Entries (W a : ℕ) (P : ℚ[X]) :=
  ∀ j : ℕ, j ≤ W → Small ((scale W:ℚ)^j * P.coeff j) (a+10*W*j)

variable {W a b : ℕ} {P Q : ℚ[X]}

theorem entries_one (W : ℕ) : Entries W 0 1 := by
  intro j _
  cases j with
  | zero => simpa using Small.one 0
  | succ j =>
    rw [coeff_one,ite_eq_right (by omega),mul_zero]
    exact Small.zero _

theorem Entries.add (h : Entries W a P) (k : Entries W a Q) :
    Entries W (a+1) (P+Q) := by
  intro j hj
  rw [coeff_add,mul_add]
  exact ((h j hj).add (k j hj)).mono (by omega)

theorem Entries.mul (h : Entries W a P) (k : Entries W b Q) :
    Entries W (W+a+b) (P*Q) := by
  intro j hj
  rw [coeff_mul,mul_sum]
  refine (small_sum (b:=W) (a:=a+b+10*W*j) _ _ ?_ ?_).mono (by omega)
  · rw [Finset.Nat.card_antidiagonal]
    exact (Nat.succ_le_succ hj).trans Nat.lt_two_pow_self
  intro z hz
  have e := mem_antidiagonal.mp hz
  rw [← e,pow_add,mul_mul_mul_comm]
  exact ((h _ (by omega : z.1 ≤ W)).mul (k _ (by omega : z.2 ≤ W))).mono (by
    rw [mul_add];omega)

theorem Entries.pow (h : Entries W a P) (i : ℕ) :
    Entries W ((W+a)*i) (P^i) := by
  induction i with
  | zero => simpa using entries_one W
  | succ i ih =>
    rw [pow_succ',Nat.mul_succ,add_comm ((W+a)*i)]
    exact h.mul ih

theorem Entries.up (h : Entries W a P) {k : ℕ} (hk : 0 < k) (hu : k ≤ W) :
    Entries W a (P * X * C (k:ℚ)⁻¹) := by
  intro j hj
  rw [coeff_mul_C]
  cases j with
  | zero =>
    rw [coeff_mul_X_zero,zero_mul,mul_zero]
    exact Small.zero _
  | succ j =>
    rw [coeff_mul_X,pow_succ,mul_mul_mul_comm]
    exact ((h j (by omega)).mul (step_size hk hu)).mono (by rw [Nat.mul_succ];omega)

def bin (k : ℕ) : ℚ[X] := descPochhammer ℚ k * C (k.factorial:ℚ)⁻¹

theorem bin_eval (k s : ℕ) : (bin k).eval (s:ℚ) = s.choose k := by
  rw [bin,eval_mul,eval_C,Nat.cast_choose_eq_descPochhammer_div,div_eq_mul_inv]

theorem bin_zero : bin 0 = 1 := by simp [bin]

theorem bin_deg (k : ℕ) : (bin k).natDegree = k := by
  have h : (k.factorial:ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  rw [bin,natDegree_mul_C (inv_ne_zero h),descPochhammer_natDegree]

theorem bin_ne (k : ℕ) : bin k ≠ 0 := by
  intro he
  have := bin_eval k k
  simp [he] at this

def trail : ℕ → ℚ[X]
  | 0 => 1
  | k+1 => trail k * X * C ((k:ℚ)+1)⁻¹ - trail k

theorem trail_bound (k : ℕ) (hk : k ≤ W) : Entries W k (trail k) := by
  induction k with
  | zero => exact entries_one _
  | succ k ih =>
    have ht := ih (by omega)
    have hv := ht.up (Nat.succ_pos k) hk
    rw [Nat.cast_succ] at hv
    intro j hj
    rw [trail,coeff_sub,mul_sub]
    exact ((hv j hj).sub (ht j hj)).mono (by omega)

theorem bin_succ (k : ℕ) : bin (k+1) = trail k * X * C (((k+1:ℕ):ℚ)⁻¹) := by
  induction k with
  | zero => simp [bin,trail]
  | succ k ih =>
    have h : bin (k+1+1) = bin (k+1) * (X - C ((k+1:ℕ):ℚ)) * C (((k+1+1:ℕ):ℚ)⁻¹) := by
      rw [bin,bin,descPochhammer_succ_right,Nat.factorial_succ (k+1),Nat.cast_mul,
        mul_inv_rev,map_mul,map_natCast]
      ring
    rw [h,ih,trail,← Nat.cast_succ]
    have e : C (((k+1:ℕ):ℚ)⁻¹) * C (((k+1:ℕ):ℚ)) = (1:ℚ[X]) := by
      rw [← map_mul,inv_mul_cancel₀ (by positivity),map_one]
    linear_combination -trail k * X * C (((k+1+1:ℕ):ℚ)⁻¹) * e


theorem Entries.mono (h : Entries W a P) (hab : a ≤ b) : Entries W b P :=
  fun j hj => (h j hj).mono (by omega)

theorem pascal (k : ℕ) : taylor 1 (bin (k+1)) = bin (k+1) + bin k := by
  apply eq_of_infinite_eval_eq
  apply Set.Infinite.mono _ (Set.infinite_range_of_injective
    (f:=fun x : ℕ => (x:ℚ)) Nat.cast_injective)
  rintro _ ⟨s,rfl⟩
  simp only [Set.mem_ofPred_eq,taylor_eval,← Nat.cast_succ,eval_add,bin_eval,
    Nat.choose_succ_succ,Nat.cast_add,add_comm]

theorem entries_bin (s k : ℕ) (hk : k ≤ W) : Entries W (s+W) (taylor (s:ℚ) (bin k)) := by
  induction s generalizing k with
  | zero =>
    rw [Nat.cast_zero,taylor_zero]
    cases k with
    | zero =>
      rw [bin_zero]
      exact (entries_one W).mono (Nat.zero_le _)
    | succ k =>
      rw [bin_succ]
      exact ((trail_bound k (by omega : k ≤ W)).up (Nat.succ_pos k) hk).mono (by omega)
  | succ s ih =>
    cases k with
    | zero =>
      rw [bin_zero,taylor_one,map_one]
      exact (entries_one W).mono (Nat.zero_le _)
    | succ k =>
      rw [Nat.cast_succ,← taylor_taylor,pascal,map_add]
      exact ((ih (k+1) hk).add (ih k (by omega))).mono (by omega)

def basisJet (W a k : ℕ) := bin W ^ a * bin k

theorem basis_nonzero (W a k) : basisJet W a k ≠ 0 :=
  mul_ne_zero (pow_ne_zero _ (bin_ne _)) (bin_ne _)

theorem basis_degree (W a k) : (basisJet W a k).natDegree = a*W+k := by
  rw [basisJet,natDegree_mul (pow_ne_zero _ (bin_ne _)) (bin_ne _),natDegree_pow,bin_deg,bin_deg]

theorem basis_size (s i k j : ℕ) (hk : k ≤ W) (hj : j ≤ W) :
    Small ((scale W:ℚ)^j * (hasseDeriv j (basisJet W i k)).eval (s:ℚ))
      ((s+2*W)*(i+1)+10*W*j) := by
  rw [← taylor_coeff,basisJet,taylor_mul,taylor_pow]
  apply Entries.mono (((entries_bin s W le_rfl).pow i).mul (entries_bin s k hk)) _ j hj
  exact le_of_eq (by ring)

end SmoothConvergents.Fixed

module

public import SmoothConvergents.Realization

@[expose] public section
noncomputable section
namespace SmoothConvergents
open Real Filter Finset

/-- Fixed-support valuation bound. The comparison at height p^(p^j)
requires modulus p^(K*(j+1)). -/
def PowerGap (p : ℕ) (F : Finset ℕ) (K : ℕ) :=
  ∀ j x y : ℕ, Supported F x → Supported F y → 0 < y → y < x →
    x ≤ p^(p^j) → ¬ x ≡ y [MOD p^(K*(j+1))]

variable {F : Finset ℕ} {p K : ℕ} {N : ℕ → ℕ}

theorem positive_of_gap (hp : p.Prime) (hm : Minima p F N)
    {α : ℝ} (he : Exponent p N α) (hK : 0 < K) (hg : PowerGap p F K) :
    1 / (2*K:ℝ) ≤ α := by
  by_contra! h
  have hl := log_prime hp
  have ht := (tendsto_natCast_atTop_atTop (R:=ℝ)).atTop_mul_const hl
  obtain ⟨v,hv,hw,h₀⟩ := ((he.2 _ h).and_eventually ((ht.eventually
    (eventually_gt_atTop (2*(K:ℝ)*(log 2-log (log p)+2*log p)))).and
      (eventually_ge_atTop K))).exists
  let j := v/K - 1
  have hj : 1 ≤ v / K := (Nat.le_div_iff_mul_le hK).mpr (by simpa)
  have hv' : K*(j+1) ≤ v := by unfold j;rw [Nat.sub_add_cancel hj];exact Nat.mul_div_le _ _
  have hn : K*(j+2) > v := by
    have hh := Nat.lt_mul_div_succ v hK
    rwa [show j+2 = v/K+1 by unfold j;omega]
  have hh : p^(p^j) < (N v)^2 := by
    by_contra! hle
    have hmin := (hm v).1
    have hs : Supported F 1 := fun r hr hd ↦ (hr.not_dvd_one hd).elim
    exact hg j _ 1 (hmin.2.1.pow 2) hs zero_lt_one (one_lt_pow₀ hmin.1 (by decide))
      hle (by simpa using (hmin.2.2.down hv').square)
  have hp' := hp.pos
  have hlog := log_lt_log (by positivity) (Nat.cast_lt (α:=ℝ) |>.mpr hh)
  rw [Nat.cast_pow,Nat.cast_pow,log_pow,log_pow,Nat.cast_pow] at hlog
  have hN : 1 < (N v:ℝ) := by exact_mod_cast (hm v).1.1
  have hlog' := log_lt_log (by positivity) hlog
  rw [log_mul (by positivity) hl.ne', log_pow, log_mul (by positivity) (log_pos hN).ne'] at hlog'
  norm_num at hlog'
  have hn' : (v:ℝ) < K*((j:ℝ)+2) := by exact_mod_cast hn
  rw [div_mul_eq_mul_div,one_mul,lt_div_iff₀ (by positivity)] at hv
  change (2:ℝ)*K*(log 2-log (log p)+2*log p) < v*log p at hw
  linarith [mul_lt_mul_of_pos_right hn' hl,mul_lt_mul_of_pos_left hlog'
    (by positivity : (0:ℝ) < 2*K)]

theorem power_factor_bound {x y j : ℕ} (hp : p.Prime) (hg : PowerGap p F K)
    (hx : Supported F x) (hy : Supported F y) (hy' : 0 < y) (hlt : y < x)
    (hb : x^((p-1)*2) ≤ p^(p^j)) :
    factor p x y < p^(K*(j+1)) := by
  have hn : (p-1)*2 ≠ 0 := by have := hp.two_le;omega
  have hi := Nat.pow_lt_pow_left hlt hn
  by_contra! h
  apply hg j _ _ (hx.pow _) (hy.pow _) (pow_pos hy' _) hi hb
  symm
  rw [Nat.modEq_iff_dvd' hi.le]
  have hh : K*(j+1) ≤ multiplicity p (x^(p-1)+y^(p-1)) +
      multiplicity p (x^(p-1)-y^(p-1)) := (Nat.pow_le_pow_iff_right hp.one_lt).mp h
  apply (pow_dvd_pow p hh).trans
  rw [pow_add,pow_mul,pow_mul,Nat.sq_sub_sq]
  exact mul_dvd_mul (pow_multiplicity_dvd _ _) (pow_multiplicity_dvd _ _)


theorem part_height {r s v : ℕ} (hp : p.Prime) (a b : ℤ)
    (ha : a.natAbs ≤ 4*p^v) (hb : b.natAbs ≤ 4*p^v) :
    (part r s a b)^((p-1)*2) ≤ p^(p^(v+(r+s)*4*((p-1)*2))) := by
  let C := (r+s)*4*((p-1)*2)
  have hbase (i : ℕ) : i ≤ p^i :=
    Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hp.two_le i)
  have he : part r s a b ≤ p^(r*(4*p^v)+s*(4*p^v)) := by
    unfold part
    rw [pow_add,pow_mul p r,pow_mul p s]
    exact Nat.mul_le_mul ((Nat.pow_le_pow_left (hbase r) _).trans
      (Nat.pow_le_pow_right (pow_pos hp.pos r) (show a.toNat ≤ 4*p^v by omega))) ((Nat.pow_le_pow_left (hbase s) _).trans
      (Nat.pow_le_pow_right (pow_pos hp.pos s) (show b.toNat ≤ 4*p^v by omega)))
  refine (Nat.pow_le_pow_left he _).trans ?_
  rw [← pow_mul]
  apply Nat.pow_le_pow_right hp.pos
  rw [pow_add,show (r*(4*p^v)+s*(4*p^v))*((p-1)*2) = p^v*C by unfold C;ring]
  exact Nat.mul_le_mul_left _ (hbase C)

def SignedShort (p r s v : ℕ) (a b : ℤ) :=
  (a ≠ 0 ∨ b ≠ 0) ∧ a.natAbs ≤ 2*(p^v).sqrt ∧ b.natAbs ≤ 2*(p^v).sqrt ∧
    Rel (p^v) r s (2*a) (2*b)

def overhead (p r s : ℕ) := (r+s)*4*((p-1)*2)

theorem bounded_ray {r s v w : ℕ} (h : Primes p r s) (hg : PowerGap p {r,s} K)
    {a b m : ℤ} (hn : a ≠ 0 ∨ b ≠ 0) (ha : a.natAbs ≤ 4*p^v) (hb : b.natAbs ≤ 4*p^v)
    (hm : m ≠ 0) (hr : Rel (p^w) r s (a*m) (b*m)) :
    p^w ≤ p^(K*(v+overhead p r s+1)) * (2*m.natAbs) := by
  let x := part r s a b
  let y := part r s (-a) (-b)
  have hc (i j : ℤ) : ¬p ∣ part r s i j := h.1.coprime_iff_not_dvd.mp
    (((h.coprime.1.pow_left i.toNat).mul_left (h.coprime.2.pow_left j.toNat)).symm)
  have hsup (i j : ℤ) : Supported {r,s} (part r s i j) :=
    ((base_supported h.2.1 (show r ∈ ({r,s}:Finset ℕ) by simp)).pow _).mul
      ((base_supported h.2.2.1 (by simp)).pow _)
  have hpos (i j : ℤ) : 0 < part r s i j := Nat.mul_pos (pow_pos h.2.1.pos _) (pow_pos h.2.2.1.pos _)
  let M := m.natAbs
  have hm' : 0 < M := Int.natAbs_pos.mpr hm
  have he : Rel (p^w) r s (a*M) (b*M) := by
    rcases le_total 0 m with h'|h'
    · simpa only [M,Int.natCast_natAbs,abs_of_nonneg h'] using
        (show Rel (p^w) r s (a*m.natAbs) (b*m.natAbs) by rw [Int.natCast_natAbs,abs_of_nonneg h'];exact hr)
    · unfold M
      rw [Int.natCast_natAbs,abs_of_nonpos h']
      simpa using hr.scale (-1)
  have eq (z : ℤ) : z*(M:ℤ) = ↑(z.toNat*M) - (↑((-z).toNat*M) : ℤ) := by
    rw [Nat.cast_mul,Nat.cast_mul,← sub_mul,Int.toNat_sub_toNat_neg]
  rw [eq a,eq b] at he
  have hmod : x^M ≡ y^M [MOD p^w] := by
    unfold x y part
    rw [mul_pow,mul_pow,← pow_mul,← pow_mul,← pow_mul,← pow_mul]
    exact to_diff (h.coprime.1.pow_right w) (h.coprime.2.pow_right w) he
  rcases lt_or_gt_of_ne (part_ne h a b hn) with hlt|hgt
  · have hbound := power_factor_bound h.1 hg (hsup _ _) (hsup _ _) (hpos _ _) hlt
      (part_height h.1 (-a) (-b) (by simpa) (by simpa))
    exact (unit_bound p y x h.1 hlt (hc _ _) (hc _ _) M w hm'
      (Or.inl ((ZMod.natCast_eq_natCast_iff ..).mpr hmod.symm))).trans
        (Nat.mul_le_mul_right _ hbound.le)
  have hbound := power_factor_bound h.1 hg (hsup _ _) (hsup _ _) (hpos _ _) hgt
    (part_height h.1 a b ha hb)
  exact (unit_bound p x y h.1 hgt (hc _ _) (hc _ _) M w hm'
    (Or.inl ((ZMod.natCast_eq_natCast_iff ..).mpr hmod))).trans
      (Nat.mul_le_mul_right _ hbound.le)


theorem ray_length {r s v w : ℕ} (h : Primes p r s) (hg : PowerGap p {r,s} K)
    {a b c d : ℤ} (hu : SignedShort p r s v a b) (hz : SignedShort p r s w c d)
    (he : a*d=b*c) : w ≤ 2*(K*(v+overhead p r s+1)+2) := by
  obtain ⟨hne,ha,hb,_⟩ := hu
  obtain ⟨hne',hc,hd,hz⟩ := hz
  have h₂ : 2*a ≠ 0 ∨ 2*b ≠ 0 := by omega
  have h₁ : (p^v).sqrt ≤ p^v := Nat.sqrt_le_self _
  have ha' : (2*a).natAbs ≤ 4*p^v := by rw [Int.natAbs_mul];norm_num;omega
  have hb' : (2*b).natAbs ≤ 4*p^v := by rw [Int.natAbs_mul];norm_num;omega
  let M := K*(v+overhead p r s+1)
  have hq : p^w ≤ p^M * (2*(2*(p^w).sqrt)) := by
    rcases hne' with hn|hn
    · have hh : Rel (p^w) r s (2*a*c) (2*b*c) := by
        convert hz.scale a using 1
        · ring
        · linear_combination -2*he
      exact (bounded_ray h hg h₂ ha' hb' hn hh).trans
        (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hc))
    have hh : Rel (p^w) r s (2*a*d) (2*b*d) := by
      convert hz.scale b using 1
      · linear_combination 2*he
      · ring
    exact (bounded_ray h hg h₂ ha' hb' hn hh).trans
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hd))
  have ht : p^w ≤ p^(M+2)*(p^w).sqrt := by
    apply hq.trans
    rw [pow_add, mul_assoc,← mul_assoc 2]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h.1.two_le 2))
  have hh := Nat.pow_le_pow_left ht 2
  rw [mul_pow,pow_two (p^w),pow_two (p^w).sqrt] at hh
  have ht' := hh.trans (Nat.mul_le_mul_left _ (Nat.sqrt_le _))
  have hf := Nat.le_of_mul_le_mul_right ht' (pow_pos h.1.pos _)
  rw [← pow_mul,mul_comm (M+2)] at hf
  exact (Nat.pow_le_pow_iff_right h.1.one_lt).mp hf

theorem frequency_of_gap {r s : ℕ} (h : Primes p r s) (hg : PowerGap p {r,s} K)
    (a b : ℕ → ℤ) (hs : ∀ v, SignedShort p r s v (a v) (b v)) (v : ℕ)
    (hv : overhead p r s + 1 ≤ v) :
    ∃ w ≥ v, w+1 ≤ (4*K+5)*v ∧ a w*b (w+1) ≠ b w*a (w+1) := by
  by_contra! ht
  have he (w : ℕ) (hw : v ≤ w) (hw' : w ≤ (4*K+5)*v) : a v*b w=b v*a w := by
    induction w, hw using Nat.le_induction with
    | base => exact mul_comm ..
    | succ w hw ih => exact parallel (hs w).1 (ih (by omega)) (ht w hw hw')
  have hl : v ≤ (4*K+5)*v := Nat.le_mul_of_pos_left _ (by omega)
  have h₁ := ray_length h hg (hs v) (hs _) (he _ hl le_rfl)
  have h₂ := Nat.mul_le_mul_left K (show v+overhead p r s+1 ≤ 2*v by omega)
  nlinarith

end SmoothConvergents

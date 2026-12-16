module

public import SmoothConvergents.Count
public import SmoothConvergents.Split

@[expose] public section
noncomputable section
namespace SmoothConvergents
open Real Filter Finset

variable {p n v u K q : ℕ}

theorem Signed.times {x y : ℕ} (h : Signed q x 1) (h' : Signed q y 1) :
    Signed q (x*y) 1 := by
  unfold Signed at *
  push_cast at *
  rcases h with h|h <;> rcases h' with h'|h' <;> simp [h,h']

theorem power_height (hp : p.Prime) (hn : 1 < n) :
    factor p n 1 ≤ n^(2*p) := by
  have hp' := hp.two_le
  let t := n^(p-1)
  have ht : 1 < t := one_lt_pow₀ hn (by omega)
  have h₁ : p^multiplicity p (t+1) ≤ t+1 := Nat.le_of_dvd (by omega) (pow_multiplicity_dvd _ _)
  have h₂ : p^multiplicity p (t-1) ≤ t-1 := Nat.le_of_dvd (by omega) (pow_multiplicity_dvd _ _)
  unfold factor
  rw [one_pow,pow_add]
  refine (Nat.mul_le_mul h₁ h₂).trans ?_
  have hh : t ≤ n^p := Nat.pow_le_pow_right (by omega) (by omega)
  rw [mul_comm 2 p,pow_mul]
  nlinarith [Nat.sub_add_cancel ht.le, Nat.pow_le_pow_left hh 2]

theorem separated (hp : p.Prime) (hn : 1 < n) (hd : ¬p ∣ n)
    (hu : u ≤ v) (hv : 0 < v) (h : n ≤ p^(K*v)) {m : ℕ} (hm : 0 < m)
    (hm' : m < p^u) : ¬Signed (p^((2*p*K+3)*v)) (n^m) 1 := by
  intro hs
  have hh := unit_bound p n 1 hp hn hd hp.not_dvd_one m _ hm (by rw [one_pow];exact hs)
  have ha := (power_height hp hn).trans (Nat.pow_le_pow_left h (2*p))
  have hb : 2*m ≤ p^(v+1) := by
    rw [pow_succ,mul_comm _ p]
    exact Nat.mul_le_mul hp.two_le (hm'.le.trans (Nat.pow_le_pow_right hp.pos hu))
  have hc := hh.trans (Nat.mul_le_mul ha hb)
  rw [← pow_mul,← pow_add] at hc
  apply (Nat.pow_lt_pow_right hp.one_lt (show K*v*(2*p)+(v+1) < (2*p*K+3)*v by
    rw [add_mul,show 2*p*K*v = K*v*(2*p) by ring];omega)).not_ge hc

theorem sign_prod {ι : Type} (s : Finset ι) (f : ι → ℕ) (h : ∀ i ∈ s, Signed q (f i) 1) :
    Signed q (∏ i ∈ s, f i) 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Signed]
  | @insert i s hi ih =>
    rw [prod_insert hi]
    exact (h i (mem_insert_self ..)).times (ih fun j hj ↦ h j (mem_insert_of_mem hj))

theorem digits_unique {d B : ℕ} (f m : Fin d → ℕ) (hf : ∀ i, 0 < f i)
    (hsep : ∀ i t, 0 < t → t < B → ¬Signed (m i) (f i^t) 1)
    (hs : ∀ i j, i < j → Signed (m i) (f j) 1)
    (s : Finset (Fin d)) (a b : Fin d → Fin B)
    (he : ∏ i ∈ s, f i^(a i).val = ∏ i ∈ s, f i^(b i).val) :
    ∀ j ∈ s, a j = b j := by
  induction s using Finset.strongInductionOn
  · rename_i s ih
    by_cases hz : s.Nonempty
    · let i := s.min' hz
      have hi : i ∈ s := min'_mem s hz
      let R (c : Fin d → Fin B) := ∏ j ∈ s.erase i, f j^(c j).val
      have hr (c : Fin d → Fin B) : Signed (m i) (R c) 1 := by
        apply sign_prod
        intro j hj
        have hij : i < j := lt_of_le_of_ne (min'_le _ j (mem_erase.mp hj).2)
          (mem_erase.mp hj).1.symm
        simpa using (hs i j hij).pow (c j).val
      have cmp (c e : Fin d → Fin B)
          (eq : f i^(c i).val * R c = f i^(e i).val * R e) : (c i).val ≤ (e i).val := by
        by_contra! hh
        have ht : f i^((c i).val-(e i).val) * R c = R e := by
          apply Nat.eq_of_mul_eq_mul_left (pow_pos (hf i) (e i).val)
          rw [← mul_assoc,← pow_add,Nat.add_sub_of_le hh.le]
          exact eq
        exact hsep i ((c i).val-(e i).val) (by omega) (by have := (c i).isLt;omega) ((hr c).quotient (by rw [ht];exact hr e))
      rw [← mul_prod_erase _ _ hi,← mul_prod_erase s (fun i ↦ f i^(b i).val) hi] at he
      have ha : a i = b i := Fin.ext (le_antisymm (cmp a b he) (cmp b a he.symm))
      rw [ha] at he
      intro j hj
      by_cases hji : j = i
      · exact hji.symm ▸ ha
      exact ih (s.erase i) (erase_ssubset hi)
        (Nat.eq_of_mul_eq_mul_left (pow_pos (hf i) _) he) j (mem_erase.mpr ⟨hji,hj⟩)
    exact fun j hj ↦ (hz ⟨j,hj⟩).elim

end SmoothConvergents

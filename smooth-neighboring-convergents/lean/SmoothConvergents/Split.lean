module

public import SmoothConvergents.Support

@[expose] public section
noncomputable section
namespace SmoothConvergents
open Real Filter Finset

variable {F : Finset ℕ} {n q r : ℕ}

theorem Signed.coprime (hs : Signed q n 1) : n.Coprime q :=
  Nat.coprime_of_mul_modEq_one n (by simpa [pow_two] using hs.square)

theorem Supported.subset (h : Supported F n) : n.primeFactors ⊆ F :=
  fun _ hu ↦ h _ (Nat.prime_of_mem_primeFactors hu) (Nat.dvd_of_mem_primeFactors hu)

theorem factors_pos (hn : 1 < n) : 0 < n.primeFactors.card := by
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd hn.ne'
  exact card_pos.mpr ⟨p,Nat.mem_primeFactors.mpr ⟨hp,hd,by omega⟩⟩

theorem support_count (hn : Eligible F q n) (hq : Supported F q) :
    n.primeFactors.card + q.primeFactors.card ≤ F.card := by
  have hd : Disjoint n.primeFactors q.primeFactors := by
    refine disjoint_left.mpr fun p hp hq' ↦ ?_
    have h := hn.2.2.coprime
    exact (Nat.prime_of_mem_primeFactors hp).not_dvd_one (h.gcd_eq_one ▸
      Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hq'))
  rw [← card_union_of_disjoint hd]
  exact card_le_card (union_subset hn.2.1.subset hq.subset)

theorem only_prime (hn : 1 < n) (hs : Supported F n) (hc : n.primeFactors.card ≤ 1) :
    ∃ r ∈ F, ∃ m : ℕ, 0 < m ∧ n = r^m := by
  obtain ⟨r,hr⟩ := card_eq_one.mp (le_antisymm hc (factors_pos hn))
  have ht := Nat.prod_primeFactors_pow_factorization (show n ≠ 0 by omega)
  rw [hr,prod_singleton] at ht
  refine ⟨r,hs.subset (by rw [hr];simp),_,?_,ht⟩
  by_contra! hh
  rw [show n.factorization r = 0 by omega,pow_zero] at ht
  omega

def priceFactor (F : Finset ℕ) := ∏ p ∈ F, ∏ r ∈ F, factor p r 1

theorem priceFactor_pos (hF : ∀ p ∈ F, Nat.Prime p) : 0 < priceFactor F := by
  refine prod_pos fun p hp ↦ prod_pos fun r _ ↦ ?_
  exact pow_pos (hF p hp).pos _

theorem powers_dvd (hF : ∀ p ∈ F, Nat.Prime p) (hq : Supported F q) (hr : r ∈ F)
    (m : ℕ) (hm : 0 < m) (hs : Signed q (r^m) 1) : q ∣ priceFactor F * (2*m) := by
  rw [Nat.dvd_iff_prime_pow_dvd_dvd]
  intro p k hp hd
  by_cases hk : k = 0
  · simp [hk]
  have hd' := (dvd_pow_self p hk).trans hd
  have ht := hq p hp hd'
  have hrp : ¬ p ∣ r := fun h ↦ hp.not_dvd_one (hs.coprime.gcd_eq_one ▸
    Nat.dvd_gcd (h.trans (dvd_pow_self r hm.ne')) hd')
  have he : factor p r 1 ∣ priceFactor F :=
    (dvd_prod_of_mem (fun r ↦ factor p r 1) hr).trans
      (dvd_prod_of_mem (fun p ↦ ∏ r ∈ F, factor p r 1) ht)
  apply dvd_trans _ (mul_dvd_mul he (dvd_refl (2*m)))
  apply unit_dvd p r 1 hp (hF r hr).one_lt hrp hp.not_dvd_one m k hm
  let f := ZMod.castHom hd (ZMod (p^k))
  rw [one_pow]
  rcases hs with h|h
  · exact Or.inl (by simpa using congrArg f h)
  exact Or.inr (by simpa using congrArg f h)

end SmoothConvergents

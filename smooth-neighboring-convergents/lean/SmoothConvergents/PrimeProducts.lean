module

public import SmoothConvergents.Estimate
public import SmoothConvergents.Measure

@[expose] public section
noncomputable section
namespace SmoothConvergents.Fixed
open Finset


variable {p n d x y j W : ℕ} {F : Finset ℕ}

theorem recover {q : Fin n → ℕ} (hu : Function.Injective q) (hq : ∀ i, (q i).Prime)
    (w : Fin n → ℕ) (i : Fin n) :
    (∏ k, q k ^ w k).factorization (q i) = w i := by
  rw [Nat.factorization_prod (fun k _ => pow_ne_zero _ (hq k).ne_zero)]
  change Finsupp.applyAddHom (q i) _ = _
  rw [map_sum,sum_eq_single i]
  · simp [(hq i).factorization,Nat.factorization_pow]
  · intro k _ hki
    simp [Nat.factorization_pow,(hq k).factorization,Finsupp.single_eq_of_ne (hu.ne hki.symm)]
  · simp

theorem unique_powers {q : Fin n → ℕ} (hu : Function.Injective q) (hq : ∀ i, (q i).Prime)
    {a : ℕ} (ha : 1 ≤ a) :
    Function.Injective (fun u : Fin n → ℕ => ∏ i, (q i^a) ^ u i) := by
  intro u v he
  simp only [← pow_mul] at he
  funext i
  have he' := congrArg (fun t : ℕ => t.factorization (q i)) he
  rw [recover hu hq (fun j => a*u j),recover hu hq (fun j => a*v j)] at he'
  exact Nat.eq_of_mul_eq_mul_left ha he'

theorem over_support (e : Fin n ≃ F) (hx : Supported F x) (hx' : 0 < x) (a : ℕ) :
    (∏ i, ((e i).val^a)^x.factorization (e i).val) = x^a := by
  have hu : x.primeFactors ⊆ F := fun _ h => hx _ (Nat.prime_of_mem_primeFactors h)
    (Nat.dvd_of_mem_primeFactors h)
  have he : ∏ i, (e i).val^x.factorization (e i).val = x := by
    rw [e.prod_comp (fun z : F => z.val^x.factorization z.val)]
    have hp := prod_attach F (fun t => t^x.factorization t)
    rw [show (∏ z : F, z.val^x.factorization z.val) = (∏ t ∈ F, t^x.factorization t) from hp]
    refine (prod_subset hu (f:=fun t => t^x.factorization t) ?_).symm.trans
      (Nat.prod_primeFactors_pow_factorization hx'.ne').symm
    intro t _ ht
    have h0 : x.factorization t = 0 := by
      by_cases hh : t.Prime
      · exact Nat.factorization_eq_zero_of_not_dvd fun hd => ht (Nat.mem_primeFactors.mpr
          ⟨hh,hd,hx'.ne'⟩)
      exact Nat.factorization_eq_zero_of_not_prime x hh
    simp [h0]
  calc
    _ = ∏ i, ((e i).val^x.factorization (e i).val)^a :=
      prod_congr rfl fun i _ => by rw [← pow_mul,mul_comm a,pow_mul]
    _ = _ := by rw [prod_pow,he]

theorem choose_first (hx : Supported F x) (hy : Supported F y) (hy' : 0 < y)
    (hlt : y < x) :
    ∃ e : Fin (F.card-1+1) ≃ F, x.factorization (e 0).val ≠ y.factorization (e 0).val := by
  have h : ∃ t ∈ F, x.factorization t ≠ y.factorization t := by
    by_contra! hn
    apply hlt.ne'
    refine Nat.eq_of_factorization_eq (by omega) hy'.ne' fun t => ?_
    by_cases ht : t ∈ F
    · exact hn t ht
    by_cases hq : t.Prime
    · rw [Nat.factorization_eq_zero_of_not_dvd (fun hd => ht (hx t hq hd)),
        Nat.factorization_eq_zero_of_not_dvd (fun hd => ht (hy t hq hd))]
    rw [Nat.factorization_eq_zero_of_not_prime _ hq,Nat.factorization_eq_zero_of_not_prime _ hq]
  obtain ⟨t,ht,hn⟩ := h
  have hh := card_pos.mpr (show F.Nonempty from ⟨t,ht⟩)
  let f : F ≃ Fin (F.card-1+1) := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe];omega)
  refine ⟨(Equiv.swap 0 (f ⟨t,ht⟩)).trans f.symm,?_⟩
  simpa using hn

theorem height {q : ℕ} (hq : q.Prime)
    (hx : x ≤ p^(p^j)) (hw : p*(j+1) ≤ W) :
    x.factorization q ≤ 2^W := by
  have hb : p ≤ q^p := Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hq.two_le _)
  have hh : x ≤ q^(p*(p^j)) := by rw [pow_mul];exact hx.trans (Nat.pow_le_pow_left hb _)
  apply (Nat.factorization_le_of_le_pow hh).trans
  rw [← pow_succ']
  exact (Nat.pow_le_pow_left Nat.lt_two_pow_self.le (j+1)).trans
    (by rw [← pow_mul];exact Nat.pow_le_pow_right (by decide) hw)

end SmoothConvergents.Fixed

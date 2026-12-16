module

public import SmoothConvergents.Separated

@[expose] public section
noncomputable section
namespace SmoothConvergents
open Real Filter Finset

theorem short_dependence {F : Finset ℕ} {B L : ℕ} (hF : ∀ r ∈ F, Nat.Prime r)
    (f : Fin (F.card+1) → ℕ) (hf : ∀ i, 0 < f i) (hs : ∀ i, Supported F (f i))
    (hu : ∀ i, f i ≤ 2^L) (hB : ((L+1)*(F.card+1))^F.card < B) :
    ∃ a b : Fin (F.card+1) → Fin B, a ≠ b ∧
      (∏ i, f i^(a i).val) = ∏ i, f i^(b i).val := by
  classical
  let d := F.card
  let G (a : Fin (F.card+1) → Fin B) := ∏ i, f i^(a i).val
  have hg (a : Fin (F.card+1) → Fin B) : 0 < G a := prod_pos fun i _ ↦ pow_pos (hf i) _
  have h₀ : 0 < B := lt_of_le_of_lt (Nat.zero_le _) hB
  have h (a : Fin (F.card+1) → Fin B) (r : F) :
      (G a).factorization r < B*((L+1)*(d+1)) := by
    have hr := (hF r r.property).two_le
    have hv : G a ≤ (r:ℕ)^(L*B*(d+1)) := by
      calc
        _ ≤ ∏ _i : Fin (F.card+1), (r:ℕ)^(L*B) := by
          refine prod_le_prod fun i _ ↦ ?_
          rw [pow_mul]
          exact (Nat.pow_le_pow_left ((hu i).trans (Nat.pow_le_pow_left hr L)) _).trans
            (Nat.pow_le_pow_right (by exact pow_pos (by omega) L) (a i).isLt.le)
        _ = _ := by rw [prod_const,card_univ,Fintype.card_fin,pow_mul _ _ (d+1)]
    apply (Nat.factorization_le_of_le_pow hv).trans_lt
    have : 0 < B*(d+1) := by positivity
    nlinarith
  let T (a : Fin (F.card+1) → Fin B) : F → Fin (B*((L+1)*(d+1))) :=
    fun r ↦ ⟨_,h a r⟩
  have hc : Fintype.card (F → Fin (B*((L+1)*(d+1)))) <
      Fintype.card (Fin (F.card+1) → Fin B) := by
    simp only [Fintype.card_fun,Fintype.card_fin,Fintype.card_coe,d,mul_pow,pow_succ]
    exact Nat.mul_lt_mul_of_pos_left (by rwa [mul_pow] at hB) (by positivity)
  obtain ⟨a,b,hne,he⟩ := Fintype.exists_ne_map_eq_of_card_lt T hc
  refine ⟨a,b,hne,Nat.eq_of_factorization_eq (hg a).ne' (hg b).ne' ?_⟩
  intro r
  by_cases hr : r ∈ F
  · exact congrArg Fin.val (congrFun he ⟨r,hr⟩)
  have hz (c : Fin (F.card+1) → Fin B) : (G c).factorization r = 0 := by
    by_cases hp : r.Prime
    · apply Nat.factorization_eq_zero_of_not_dvd
      intro hd
      obtain ⟨i,_,hi⟩ := (hp.prime.dvd_finsetProd_iff _).mp hd
      exact hr (hs i r hp (hp.dvd_of_dvd_pow hi))
    exact Nat.factorization_eq_zero_of_not_prime _ hp
  exact (hz a).trans (hz b).symm

theorem poly_gap (p A d : ℕ) (hp : p.Prime) :
    ∀ᶠ u : ℕ in atTop, ((A*u+1)*(d+1))^d < p^u := by
  let C := (A+1)*(d+1)
  have h := (tendsto_pow_const_div_const_pow_of_one_lt d
    (show (1:ℝ) < p by exact_mod_cast hp.one_lt)).const_mul ((C:ℝ)^d)
  rw [mul_zero] at h
  filter_upwards [h.eventually (gt_mem_nhds zero_lt_one),eventually_ge_atTop 1] with u hu hu'
  have he : (C:ℝ)^d * ((u:ℝ)^d/(p:ℝ)^u) < 1 := hu
  have := hp.pos
  rw [← mul_div_assoc,div_lt_one (by positivity),← mul_pow] at he
  have hh : (C*u)^d < p^u := by exact_mod_cast he
  refine lt_of_le_of_lt (Nat.pow_le_pow_left ?_ d) hh
  unfold C
  rw [mul_assoc,mul_comm (d+1),← mul_assoc]
  exact Nat.mul_le_mul_right _ (by nlinarith)


/-- One exponent must escape each fixed linear envelope, even when
we know only the support and the congruences at the chosen levels. -/
theorem large_products {p : ℕ} {F : Finset ℕ} {N : ℕ → ℕ} (hp : SystemOfPrimes p F)
    (hm : Minima p F N) (K : ℕ) : ∃ᶠ v : ℕ in atTop, p^(K*v) < N v := by
  by_contra! h
  let A := 2*p*K+3
  let B := p*K*A^F.card
  obtain ⟨u,h₀,hh,hu⟩ := ((poly_gap p B F.card hp.1).and
    (eventually_ge_atTop 1 |>.and (eventually_atTop.2 (show ∃ m : ℕ, ∀ u ≥ m,
       ∀ v ≥ u, N v ≤ p^(K*v) by
         obtain ⟨m,hm'⟩ := eventually_atTop.1 h
         exact ⟨m,fun u hu v hv ↦ hm' v (hu.trans hv)⟩)))).exists
  let v (i : Fin (F.card+1)) := u*A^i.val
  let f (i : Fin (F.card+1)) := N (v i)
  let m (i : Fin (F.card+1)) := p^(A*v i)
  have ha : 0 < A := by unfold A;omega
  have hv (i : Fin (F.card+1)) : u ≤ v i := Nat.le_mul_of_pos_right u (pow_pos ha _)
  have hn (i : Fin (F.card+1)) := (hm (v i)).1
  have hf (i : Fin (F.card+1)) : 0 < f i := Nat.zero_lt_of_lt (hn i).1
  have hl (i : Fin (F.card+1)) : f i ≤ 2^(B*u) := by
    have hi : v i ≤ u*A^F.card :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right ha (by omega))
    calc
      _ ≤ p^(K*v i) := hu _ (hv i)
      _ ≤ (2^p)^(K*v i) := Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
      _ ≤ 2^(B*u) := by
        rw [← pow_mul]
        apply Nat.pow_le_pow_right (by decide)
        unfold B
        rw [← mul_assoc p K (v i),mul_assoc (p*K) _ u,mul_comm _ u]
        exact Nat.mul_le_mul_left _ hi
  obtain ⟨a,b,hne,he⟩ := short_dependence (fun r hr ↦ (hp.2.2 r hr).1)
    f hf (fun i ↦ (hn i).2.1) hl h₀
  have hsep (i : Fin (F.card+1)) (t : ℕ) (ht : 0 < t) (ht' : t < p^u) :
      ¬Signed (m i) (f i^t) 1 := by
    have hpos := hh.trans (hv i)
    have hd : ¬p ∣ f i := fun hd ↦ hp.1.not_dvd_one ((hn i).2.2.coprime.gcd_eq_one ▸
      Nat.dvd_gcd hd (dvd_pow_self p (show v i ≠ 0 by omega)))
    exact separated hp.1 (hn i).1 hd (hv i) hpos (hu _ (hv i)) ht ht'
  have hs (i j : Fin (F.card+1)) (hij : i < j) : Signed (m i) (f j) 1 := by
    apply (hn j).2.2.down
    change A * (u*A^i.val) ≤ u*A^j.val
    rw [mul_left_comm,← pow_succ']
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right ha hij)
  exact hne (funext fun i ↦ digits_unique f m hf hsep hs univ a b he i (mem_univ i))

end SmoothConvergents

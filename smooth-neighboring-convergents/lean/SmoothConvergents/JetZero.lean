module

public import SmoothConvergents.Newton

@[expose] public section
noncomputable section
namespace SmoothConvergents.Fixed
open Finset Polynomial


def lengthP (P : ℚ[X]) := if P = 0 then 0 else P.natDegree + 1

def diff (r b : ℚ) (P : ℚ[X]) := taylor 1 P * C r - P * C b

theorem diff_bound (r b : ℚ) (P : ℚ[X]) :
    (diff r b P).natDegree ≤ P.natDegree := by
  apply (natDegree_sub_le ..).trans
  exact max_le ((natDegree_mul_C_le (taylor 1 P) r).trans (natDegree_taylor ..).le)
    (natDegree_mul_C_le P b)

theorem length_bound (r b : ℚ) (P : ℚ[X]) :
    lengthP (diff r b P) ≤ lengthP P := by
  by_cases hp : P = 0
  · simp [hp,diff]
  unfold lengthP
  split
  · exact Nat.zero_le _
  exact Nat.succ_le_succ (diff_bound ..)

theorem diff_top (r b : ℚ) (P : ℚ[X]) :
    (diff r b P).coeff P.natDegree = P.leadingCoeff * (r-b) := by
  rw [diff,coeff_sub,coeff_mul_C,coeff_mul_C,coeff_taylor_natDegree,coeff_natDegree,mul_sub]

theorem length_drop (r : ℚ) {P : ℚ[X]} (hp : P ≠ 0) :
    lengthP (diff r r P) < lengthP P := by
  rw [lengthP,lengthP,ite_eq_right hp]
  split
  · exact Nat.succ_pos _
  rename_i hn
  apply Nat.succ_lt_succ
  apply lt_of_le_of_ne (diff_bound ..)
  intro h
  exact (leadingCoeff_ne_zero.mpr hn) (by rw [← coeff_natDegree,h,diff_top,sub_self,mul_zero])

/-- The first sum of the multiplicities many terms determines every coefficient. -/
theorem sequence_zero {ι : Type} [Fintype ι] (r : ι → ℚ) (hr : Function.Injective r)
    (hp : ∀ i, r i ≠ 0) (N : ℕ) (P : ι → ℚ[X]) (hn : ∑ i, lengthP (P i) ≤ N)
    (hz : ∀ s : ℕ, s < N → ∑ i, (P i).eval (s:ℚ) * r i ^ s = 0) :
    ∀ i, P i = 0 := by
  classical
  induction N generalizing P with
  | zero =>
    intro i
    by_contra h
    have h1 := (single_le_sum (f:=fun i => lengthP (P i)) (fun i _ => Nat.zero_le _)
      (mem_univ i)).trans hn
    simp [lengthP,h] at h1
  | succ N ih =>
    intro i
    by_contra h
    let Q (j) := diff (r j) (r i) (P j)
    have hh : ∑ j, lengthP (Q j) < ∑ j, lengthP (P j) :=
      sum_lt_sum (fun _ _ => length_bound ..) ⟨i,mem_univ _,length_drop _ h⟩
    have he : ∀ j, Q j = 0 := by
      apply ih Q (by omega)
      intro s hs
      rw [← hz (s+1) (by omega)]
      refine Eq.trans (b:= (∑ j, (P j).eval ((s+1:ℕ):ℚ) * r j ^ (s+1)) - (∑ j, (P j).eval (s:ℚ) * r j ^ s) * r i) ?_ (by rw [hz s (by omega),zero_mul,sub_zero])
      rw [sum_mul,← sum_sub_distrib]
      refine sum_congr rfl fun j _ => ?_
      simp only [Q,diff,eval_sub,eval_mul,eval_C,taylor_eval,pow_succ,Nat.cast_succ]
      ring
    have hj (j) (hji : j ≠ i) : P j = 0 := by
      have ht := diff_top (r j) (r i) (P j)
      rw [show diff (r j) (r i) (P j) = 0 from he j,coeff_zero] at ht
      exact leadingCoeff_eq_zero.mp ((mul_eq_zero.mp ht.symm).resolve_right
        (sub_ne_zero.mpr (hr.ne hji)))
    have h1 := (single_le_sum (f:=fun i => lengthP (P i)) (fun i _ => Nat.zero_le _)
      (mem_univ i)).trans hn
    rw [lengthP,ite_eq_right h] at h1
    apply h
    apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero (P i)
      (f:=fun a : Fin (N+1) => (a.val:ℚ)) (fun _ _ ha => Fin.ext (Nat.cast_injective ha))
    · intro a
      have h2 := hz a.val a.isLt
      rw [sum_eq_single_of_mem i (mem_univ _) (fun j _ hji => by simp [hj j hji])] at h2
      exact (mul_eq_zero.mp h2).resolve_right (pow_ne_zero _ (hp i))
    rw [Fintype.card_fin]
    omega


theorem distinct_degrees {ι : Type} [Fintype ι] (P : ι → ℚ[X])
    (hp : ∀ i, P i ≠ 0) (hd : Function.Injective (fun i => (P i).natDegree))
    (c : ι → ℚ) (he : (∑ i, P i * C (c i)) = 0) : ∀ i, c i = 0 := by
  classical
  let S := univ.filter (fun i => c i ≠ 0)
  intro i
  by_contra hi
  obtain ⟨k,hk,hmax⟩ := S.exists_max_image (fun j => (P j).natDegree)
    ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  have hm := congrArg (fun Q : ℚ[X] => Q.coeff (P k).natDegree) he
  simp only [finset_sum_coeff,coeff_mul_C,coeff_zero] at hm
  rw [sum_eq_single_of_mem k (mem_univ _) ?_,coeff_natDegree] at hm
  · exact mul_ne_zero (leadingCoeff_ne_zero.mpr (hp k)) (mem_filter.mp hk).2 hm
  intro j hj hne
  by_cases hz : c j = 0
  · rw [hz,mul_zero]
  have hl := lt_of_le_of_ne (hmax j (mem_filter.mpr ⟨hj,hz⟩)) (hd.ne hne)
  rw [coeff_eq_zero_of_natDegree_lt hl,zero_mul]

abbrev Level (L W : ℕ) := Fin L × Fin W

def cell {L W : ℕ} (i : Level L W) := basisJet W i.1.val i.2.val

theorem cell_lt {L W : ℕ} (i : Level L W) :
    (cell i).natDegree < L*W := by
  rw [cell,basis_degree]
  have h := Nat.mul_le_mul_right W (show i.1.val+1 ≤ L from i.1.isLt)
  rw [Nat.succ_mul] at h
  omega

theorem cell_inj (L W : ℕ) : Function.Injective (fun i : Level L W => (cell i).natDegree) := by
  intro i j h
  simp only [cell,basis_degree] at h
  have aux (a b : Level L W) (h : a.1.val*W + a.2.val = b.1.val*W + b.2.val) :
      a.1.val ≤ b.1.val := by
    by_contra! hh
    have hl := Nat.mul_le_mul_right W hh
    rw [Nat.succ_mul] at hl
    omega
  have he := le_antisymm (aux i j h) (aux j i h.symm)
  rw [he] at h
  exact Prod.ext (Fin.ext he) (Fin.ext (by omega))

theorem cell_zero {ι : Type} [Fintype ι] {L W N : ℕ} (r : ι → ℚ)
    (hr : Function.Injective r) (hp : ∀ i, r i ≠ 0) (c : ι × Level L W → ℤ)
    (hs : Fintype.card ι * (L*W) ≤ N)
    (hz : ∀ s : ℕ, s < N →
      ∑ i : ι × Level L W, (cell i.2).eval (s:ℚ) * r i.1 ^ s * (c i:ℚ) = 0) :
    ∀ i, c i = 0 := by
  let P (i : ι) := ∑ j : Level L W, cell j * C (c (i,j):ℚ)
  have hn : ∑ i, lengthP (P i) ≤ N := by
    apply le_trans _ hs
    rw [← card_univ,← smul_eq_mul,← sum_const]
    refine sum_le_sum ?_
    intro i _
    by_cases he : P i = 0
    · simp [lengthP,he]
    have hl : 0 < L*W := by
      by_contra! hl
      have hem : IsEmpty (Level L W) := ⟨fun j => (cell_lt j).not_ge (by omega)⟩
      exact he (by simp [P])
    have hh : (P i).natDegree ≤ L*W-1 := by
      apply natDegree_sum_le_of_forall_le
      intro j _
      apply (natDegree_mul_C_le ..).trans
      exact Nat.le_sub_one_of_lt (cell_lt j)
    rw [lengthP,ite_eq_right he]
    omega
  have hm : ∀ i, P i = 0 := by
    refine sequence_zero r hr hp N P hn (fun s ht => ?_)
    rw [← hz _ ht,Fintype.sum_prod_type]
    apply sum_congr rfl
    intro i _
    unfold P
    rw [eval_finset_sum,sum_mul]
    exact sum_congr rfl fun j _ => by rw [eval_mul,eval_C];ring
  rintro ⟨i,j⟩
  exact Int.cast_eq_zero (α:=ℚ) |>.mp
    (distinct_degrees cell (fun _ => basis_nonzero _ _ _) (cell_inj L W)
      (fun j => (c (i,j):ℚ)) (hm i) j)

end SmoothConvergents.Fixed

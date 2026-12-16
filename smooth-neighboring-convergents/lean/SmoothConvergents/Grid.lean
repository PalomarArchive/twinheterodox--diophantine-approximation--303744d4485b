module

public import SmoothConvergents.GridSize

@[expose] public section
noncomputable section
namespace SmoothConvergents.Fixed
open Finset Polynomial


variable {ι : Type} [Fintype ι] {p L W d R h T H Δ : ℕ}

theorem small_kernel {κ : Type} [Fintype κ] {b E : ℕ}
    (A : κ → ι → ℚ) (hA : ∀ i j, Small (A i j) E)
    (hκ : 1 ≤ Fintype.card κ) (hn : 2 * Fintype.card κ ≤ Fintype.card ι)
    (hc : Fintype.card ι ≤ 2^b) :
    ∃ c : ι → ℤ, (∃ i, c i ≠ 0) ∧ (∀ i, Small (c i:ℚ) (1+b+E)) ∧
      (∀ i, ∑ j, A i j * (c j:ℚ) = 0) := by
  classical
  unfold Small at hA
  choose z hz hb using hA
  let f := Fintype.equivFin κ
  let g := Fintype.equivFin ι
  obtain ⟨y,⟨k,hk⟩,hy,hy'⟩ := siegel_lemma_int (M:=2^E)
    (fun i j => z (f.symm i) (g.symm j)) hκ hn (Nat.one_le_pow _ _ (by decide))
    (fun i j => by push_cast;exact hb _ _)
  refine ⟨fun i => y (g i),⟨g.symm k, by simpa using hk⟩,?_,?_⟩
  · intro i
    refine ⟨_,rfl,(hy _).trans ?_⟩
    rw [pow_add,pow_add,pow_one]
    push_cast
    have hc' : (Fintype.card ι:ℤ) ≤ 2^b := by exact_mod_cast hc
    gcongr
  · intro i
    have hp := hy' (f i)
    rw [← g.sum_comp] at hp
    simp only [Equiv.symm_apply_apply] at hp
    simp_rw [← hz,← Int.cast_mul,← Int.cast_sum,hp,Int.cast_zero]

def blocks (T : ℕ) (c : ι × Level L W → ℤ) (i : ι × Level L W) : ℚ[X] :=
  ((c i:ℚ)*(scale W:ℚ)^T) • cell i.2

def liftTo {α : Type} (L W : ℕ) (f : ι → α) (i : ι × Level L W) := f i.1

variable {r : ι → ℚ} {v : ι → Fin d → ℚ}

theorem grid_eq (c : ι × Level L W → ℤ) (s j : ℕ) (τ : Fin d → ℕ) :
    moment (liftTo L W r) (liftTo L W v) (blocks T c) s j τ =
      ∑ i, entry r v W T s j τ i * (c i:ℚ) := by
  refine sum_congr rfl fun i _ => ?_
  simp only [wt,blocks,liftTo,map_smul,eval_smul,smul_eq_mul,entry]
  ring

abbrev Row (d h T : ℕ) := Fin h × Fin (T+1) × (Fin d → Fin (T+1))

theorem start_grid (hr : ∀ i, Small (r i) R) (hv : ∀ i k, Small (v i k) (3*W))
    (ht : T ≤ W) (hw : W ≤ h) (hh : 1 ≤ h)
    (hn : 2*(h*(T+1)^(d+1)) ≤ Fintype.card ι*(L*W))
    (hc : Fintype.card ι*(L*W) ≤ 2^(2*W)) :
    ∃ c : ι × Level L W → ℤ, (∃ i, c i ≠ 0) ∧
      (∀ i, Small (c i:ℚ) (1+2*W+cost L W d R T h)) ∧
      Vanish (liftTo L W r) (liftTo L W v) (blocks T c) h T := by
  let A (i : Row d h T) (j : ι × Level L W) :=
    entry r v W T i.1 i.2.1 (fun f => i.2.2 f) j
  have hs : Fintype.card (Row d h T) = h*(T+1)^(d+1) := by
    simp only [Row,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,pow_succ']
  have hc' : Fintype.card (ι × Level L W) = Fintype.card ι*(L*W) := by simp [Level]
  obtain ⟨c,hnz,hsz,hz⟩ := small_kernel A (E:=cost L W d R T h) (b:=2*W)
    (fun i => entry_size hr hv ht hw (by have := i.1.isLt;omega : i.1.val < 2*h)
      (Nat.le_of_lt_succ i.2.1.isLt) (τ:=fun f => i.2.2 f)
      (fun f => Nat.le_of_lt_succ (i.2.2 f).isLt))
    (by rw [hs];exact Nat.mul_pos hh (by positivity)) (by rwa [hs,hc']) (by rwa [hc'])
  refine ⟨c,hnz,hsz,?_⟩
  intro s hs' j τ hτ
  rw [grid_eq]
  have ht' (f) : τ f < T+1 := by
    have := single_le_sum (f:=τ) (fun _ _ => Nat.zero_le _) (mem_univ f)
    omega
  exact hz (⟨s,hs'⟩,⟨j,by omega⟩,fun f => ⟨τ f,ht' f⟩)


omit [Fintype ι] in
theorem blocks_jets [Fact p.Prime] (c : ι × Level L W → ℤ) (ht : T ≤ W) :
    Jets p (blocks T c) T := by
  intro i s j hj
  rw [blocks,map_smul,eval_smul,smul_eq_mul,mul_assoc]
  exact (valGe_int_zero _).mul0 (cell_size i.2 s j hj ht).integral

omit [Fintype ι] in
theorem blocks_degree (c : ι × Level L W → ℤ) (i : ι × Level L W) :
    (blocks T c i).natDegree < L*W := by
  rw [blocks,smul_eq_C_mul]
  exact lt_of_le_of_lt (natDegree_C_mul_le ..) (cell_lt i.2)

theorem blocks_final (c : ι × Level L W → ℤ) (hr : Function.Injective r)
    (h0 : ∀ i, r i ≠ 0) (hl : Fintype.card ι * (L*W) ≤ h)
    (hz : Vanish (liftTo L W r) (liftTo L W v) (blocks T c) h 0) :
    ∀ i, c i = 0 := by
  refine cell_zero r hr h0 c hl fun s hs => ?_
  have hx := hz s hs 0 (fun _ => 0) (by simp)
  have hsc : (scale W:ℚ)^T ≠ 0 := pow_ne_zero _ (by exact_mod_cast (scale_pos W).ne')
  apply (mul_left_cancel₀ hsc)
  rw [mul_zero,← hx,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  simp only [wt,blocks,liftTo,hasseDeriv_zero,LinearMap.id_apply,eval_smul,smul_eq_mul,mon_0]
  ring

theorem blocks_small (c : ι × Level L W → ℤ)
    (hr : ∀ i, Small (r i) R) (hv : ∀ i k, Small (v i k) (3*W))
    (ht : T ≤ W) (hw : W ≤ h) (hh : 1 ≤ h)
    (hd : 100*(L+R+1) ≤ Δ) (hb : 100*(10+3*d)*W*T ≤ h*Δ)
    (hc : Fintype.card ι*(L*W) ≤ 2^(2*W))
    (hsz : ∀ i, Small (c i:ℚ) (1+2*W+cost L W d R T h))
    (b : ℕ) (hhb : b ≥ h) (s : ℕ) (hs : s < 2*b) (j : ℕ) (hj : j ≤ T)
    (τ : Fin d → ℕ) (hτ : ∑ k, τ k ≤ T) :
    ∃ E < b*Δ/2, Small (moment (liftTo L W r) (liftTo L W v) (blocks T c) s j τ) E := by
  refine ⟨_, cost_bound (hw.trans hhb) (hh.trans hhb) hd
    (hb.trans (Nat.mul_le_mul_right Δ hhb)),?_⟩
  rw [grid_eq,add_assoc (2*W)]
  apply small_sum _ _ (by simpa [Level] using hc)
  intro i _
  rw [mul_comm]
  have hl : cost L W d R T h ≤ cost L W d R T b := by unfold cost; gcongr
  exact ((hsz i).mono (Nat.add_le_add_left hl _)).mul
    (entry_size hr hv ht (hw.trans hhb) hs hj (fun k =>
      (single_le_sum (f:=τ) (fun _ _ => Nat.zero_le _) (mem_univ k)).trans hτ) i)


/-- Exclude a high-precision linear relation by extrapolating all moments at once. -/
theorem exclude [Fact p.Prime] (hr : ∀ i, Small (r i) R)
    (hv : ∀ i k, Small (v i k) (3*W)) (hu : Function.Injective r)
    (h0 : ∀ i, r i ≠ 0)
    (ht : H*Δ ≤ W) (hh : 8*(W+2) ≤ h)
    (hd : 100*(L+R+1) ≤ Δ) (hb : 100*(10+3*d)*W*(H*Δ) ≤ h*Δ)
    (hn : 2*(h*(H*Δ+1)^(d+1)) ≤ Fintype.card ι*(L*W))
    (hc : Fintype.card ι*(L*W) ≤ 2^(2*W))
    (hl : Fintype.card ι*(L*W) ≤ 2^H*h)
    (hI : ∀ m, m ≤ 2^H*h*Δ → ∃ a, Nonempty (Interpolation p m W r a v)) :
    False := by
  have hw : W ≤ h := by omega
  have hh' : 1 ≤ h := by omega
  obtain ⟨c,⟨i,hi⟩,hsz,hz⟩ := start_grid hr hv ht hw hh' hn hc
  have hlen : 16*(L*W) ≤ h*Δ := by
    rw [← mul_assoc, mul_comm]
    exact Nat.mul_le_mul hw (by omega)
  have hi' (m : ℕ) (hm : m ≤ 2^H*h*Δ) : ∃ a,
      Nonempty (Interpolation p m W (liftTo L W r) a (liftTo L W v)) := by
    obtain ⟨a,⟨I⟩⟩ := hI m hm
    exact ⟨liftTo L W a,⟨⟨I.B,I.q,I.ne,I.loss,fun i => I.vint i.1,
      fun i => I.rint i.1,fun i => I.model i.1,fun i => I.rel i.1⟩⟩⟩
  have hlast := stretch (blocks_jets c ht) (blocks_degree c) hz hh (by omega : 0 < Δ)
    hlen hi' (blocks_small c hr hv ht hw hh' hd hb hc hsz)
  exact hi (blocks_final c hu h0 hl hlast i)

end SmoothConvergents.Fixed

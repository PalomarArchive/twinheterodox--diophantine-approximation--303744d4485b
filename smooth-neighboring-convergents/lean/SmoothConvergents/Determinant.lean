module

public import SmoothConvergents.Transition
public import Mathlib.Topology.Instances.Irrational

@[expose] public section
noncomputable section
namespace SmoothConvergents
open Real Filter

theorem irrational_step {x : ℝ} (hx : Irrational x) :
    Irrational (Int.fract x)⁻¹ ∧ 1 < (Int.fract x)⁻¹ := by
  have hf : Irrational (Int.fract x) := hx.sub_intCast _
  exact ⟨hf.inv, one_lt_inv₀ ((Int.fract_nonneg x).lt_of_ne hf.ne_zero.symm) |>.mpr
    (Int.fract_lt_one x)⟩

theorem positive_convergent {x : ℝ} (hx : Irrational x) (h : 1 < x) (n : ℕ) :
    0 < x.convergent n := by
  have ha : (0:ℚ) < ⌊x⌋ := by
    have hi : (1:ℤ) ≤ ⌊x⌋ := Int.le_floor.mpr (by simpa using h.le)
    exact_mod_cast (show (0:ℤ) < ⌊x⌋ by omega)
  induction n generalizing x with
  | zero => rwa [Real.convergent_zero]
  | succ n ih =>
    rw [Real.convergent_succ]
    obtain ⟨hy,hy'⟩ := irrational_step hx
    exact add_pos ha (inv_pos.mpr (ih hy hy' (by exact_mod_cast (show (0:ℤ) < ⌊(Int.fract x)⁻¹⌋ from
      Int.le_floor.mpr (by simpa using hy'.le)))))

theorem prepend_pair (a : ℤ) {u : ℚ} (hu : 0 < u) :
    (((a:ℚ)+u⁻¹).den:ℤ) = u.num ∧
    ((a:ℚ)+u⁻¹).num = a*u.num+u.den := by
  have hd : (((a:ℚ)+u⁻¹).den:ℤ) = u.num := by
    rw [Rat.intCast_add_den,Rat.den_inv_of_ne_zero hu.ne', Int.natCast_natAbs,
      abs_of_pos (Rat.num_pos.mpr hu)]
  refine ⟨hd,?_⟩
  have h : (((a:ℚ)+u⁻¹).den:ℚ) = u.num := by exact_mod_cast hd
  have hn : (u.num:ℚ) ≠ 0 := by exact_mod_cast (Rat.num_pos.mpr hu).ne'
  have he := Rat.num_div_den ((a:ℚ)+u⁻¹)
  rw [h,div_eq_iff hn] at he
  have he' : (((a:ℚ)+u⁻¹).num:ℚ) = a*(u.num:ℚ)+u.den := by
    have hi : u⁻¹=(u.den:ℚ)/u.num := by rw [← inv_div, Rat.num_div_den]
    rw [he,add_mul,hi,div_mul_cancel₀ _ hn]
  exact_mod_cast he'

theorem neighbor_det {x : ℝ} (hx : Irrational x) (n : ℕ) :
    |(x.convergent n).num*(x.convergent (n+1)).den -
     (x.convergent (n+1)).num*(x.convergent n).den| = 1 := by
  induction n generalizing x with
  | zero =>
    obtain ⟨hy,ht⟩ := irrational_step hx
    obtain ⟨hd,hn⟩ := prepend_pair ⌊x⌋ (positive_convergent hy ht 0)
    rw [Real.convergent_succ,hd,hn,Real.convergent_zero]
    simp
  | succ n ih =>
    obtain ⟨hy,ht⟩ := irrational_step hx
    obtain ⟨hd,hn⟩ := prepend_pair ⌊x⌋ (positive_convergent hy ht n)
    obtain ⟨hd',hn'⟩ := prepend_pair ⌊x⌋ (positive_convergent hy ht (n+1))
    rw [Real.convergent_succ x (n+1),Real.convergent_succ x n,hd,hn,hd',hn']
    rw [← ih hy,← abs_neg]
    congr 1
    ring


theorem successor_signed {x : ℝ} (hx : Irrational x) (n : ℕ) :
    Signed (x.convergent n).den
      ((x.convergent n).num.natAbs * (x.convergent (n+1)).den) 1 := by
  have h := neighbor_det hx n
  generalize x.convergent n = u at *
  generalize x.convergent (n+1) = v at *
  have hs : ((u.num:ZMod u.den)*v.den = 1 ∨ (u.num:ZMod u.den)*v.den = -1) := by
    rcases (abs_eq (by norm_num : (0:ℤ) ≤ 1)).mp h with h|h
    · left
      simpa using congrArg (fun a : ℤ ↦ (a:ZMod u.den)) h
    right
    simpa using congrArg (fun a : ℤ ↦ (a:ZMod u.den)) h
  have h' : ((u.num.natAbs:ℕ):ZMod u.den) = u.num ∨
      ((u.num.natAbs:ℕ):ZMod u.den) = -(u.num:ZMod u.den) := by
    rw [← Int.cast_natCast,Int.natCast_natAbs]
    rcases le_total 0 u.num with hu|hu
    · exact Or.inl (by rw [abs_of_nonneg hu])
    exact Or.inr (by rw [abs_of_nonpos hu,Int.cast_neg])
  unfold Signed
  push_cast
  rcases h' with h'|h'
  · rwa [h']
  rw [h',neg_mul]
  rcases hs with hs|hs <;> simp [hs]

theorem necessary {x : ℝ} {P q Q : ℕ} (hx : Irrational x) (h : Transition x P q Q) :
    Signed q (P*Q) 1 := by
  obtain ⟨n,hp,rfl,rfl⟩ := h
  have H := (Rat.num_div_den _).trans hp
  have hd : ((x.convergent n).den:ℚ) ≠ 0 := by exact_mod_cast (x.convergent n).den_pos.ne'
  rw [div_left_inj₀ hd] at H
  have hnum : (x.convergent n).num = (P:ℤ) := by exact_mod_cast H
  simpa [hnum] using successor_signed hx n

theorem cylinder_iff (P q Q : ℕ) (hq : 0 < q) (hl : q < Q) :
    (∃ x : ℝ, Irrational x ∧ Transition x P q Q) ↔ Signed q (P*Q) 1 := by
  constructor
  · rintro ⟨x,hx,ht⟩
    exact necessary hx ht
  intro hs
  obtain ⟨x,he⟩ := patch P q Q hq hl hs
  obtain ⟨y,hy,h⟩ := dense_irrational.inter_nhds_nonempty he
  exact ⟨y,hy,h.1⟩

end SmoothConvergents

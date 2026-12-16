module

public import SmoothConvergents.PrimeProducts

@[expose] public section
noncomputable section
namespace SmoothConvergents.Fixed
open Finset


variable {p d B H L : ℕ} {F : Finset ℕ}

theorem fixed_gap (hp : p.Prime) (hf : ∀ t ∈ F, Nat.Prime t ∧ p ≠ t)
    (hd : d = F.card-1) (hb : B = (∑ t ∈ F, t)*padicExp p)
    (hH : H = rounds d B) (hL : L = width d H) :
    PowerGap p F (powerCost H L (pad p d H L)) := by
  let : Fact p.Prime := ⟨hp⟩
  intro j x y hx hy hy' hlt hsize hcong
  subst d
  obtain ⟨e,he⟩ := choose_first hx hy hy' hlt
  let q (i : Fin (F.card-1+1)) := (e i).val
  let Q i := q i^padicExp p
  have hq (i) : (q i).Prime := (hf _ (e i).property).1
  have hnp (i) : ¬p ∣ q i := fun h =>
    (hf _ (e i).property).2 ((Nat.prime_dvd_prime_iff_eq hp (hq i)).mp h)
  have h0 (i) : Q i ≠ 0 := pow_ne_zero _ (hq i).ne_zero
  have hm (i) : ValGe p 3 ((Q i:ℚ)-1) := by
    have := valGe_int_of_dvd (p:=p) (pow_padicExp_sub_one_dvd hp (hnp i))
    push_cast at this
    unfold Q
    push_cast
    exact this
  have hu : Function.Injective q := fun _ _ h => e.injective (Subtype.ext h)
  have hbase (i) : Q i ≤ 2^B := by
    have hl : q i ≤ ∑ t ∈ F, t := single_le_sum (f:=fun t => t) (fun _ _ => Nat.zero_le _)
      (e i).property
    rw [hb,pow_mul]
    exact Nat.pow_le_pow_left (hl.trans Nat.lt_two_pow_self.le) _
  let W := pad p (F.card-1) H L * (j+1)
  have hw : pad p (F.card-1) H L ≤ W := Nat.le_mul_of_pos_right _ (by omega)
  have hw' : p*(j+1) ≤ W := Nat.mul_le_mul_right _ (by unfold pad;omega)
  let u i := x.factorization (q i)
  let v i := y.factorization (q i)
  have ex : (∏ i, Q i ^ u i) = x^padicExp p := over_support e hx (by omega) _
  have ey : (∏ i, Q i ^ v i) = y^padicExp p := over_support e hy hy' _
  have hh := Nat.modEq_iff_dvd.mp (hcong.symm.pow (padicExp p))
  rw [← ex,← ey] at hh
  push_cast at hh
  refine no_relation (W:=W) hH hL hm hbase h0 (unique_powers hu hq (padicExp_pos hp))
    (le_trans (by unfold pad;omega) hw) (le_trans (by unfold pad;omega) hw) ?_ u v he
    (fun i => height (hq i) hsize hw')
    (fun i => height (hq i) (hlt.le.trans hsize) hw') hh
  unfold W powerCost
  exact le_of_eq (by ring)

def gapCost (p : ℕ) (F : Finset ℕ) :=
  let d := F.card-1
  let H := rounds d ((∑ t ∈ F, t)*padicExp p)
  let L := width d H
  powerCost H L (pad p d H L)

theorem gapCost_pos (hp : p.Prime) (F : Finset ℕ) : 0 < gapCost p F := by
  have hrounds (d B : ℕ) : 0 < rounds d B := by unfold rounds;positivity
  have hwidth (d B : ℕ) : 0 < width d (rounds d B) := by
    have := hrounds d B
    unfold width
    positivity
  exact powerCost_pos (hrounds ..) (hwidth ..) hp.pos

theorem power_gap (hp : p.Prime) (hf : ∀ t ∈ F, Nat.Prime t ∧ p ≠ t) :
    PowerGap p F (gapCost p F) :=
  fixed_gap hp hf rfl rfl rfl rfl

end SmoothConvergents.Fixed

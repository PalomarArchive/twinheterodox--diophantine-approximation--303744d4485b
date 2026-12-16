module

public import SmoothConvergents.Numbers

@[expose] public section
noncomputable section
namespace SmoothConvergents.Fixed
open Finset


variable {p d W B L m : ℕ}

abbrev Index (d L : ℕ) := Fin (d+1) → Fin L

def roots (Q : Fin (d+1) → ℕ) (x : Index d L) : ℚ := ∏ i, (Q i:ℚ)^(x i).val
def direction (b : Fin (d+1) → ℤ) (x : Index d L) (k : Fin d) : ℚ :=
  (b 0:ℚ)*(x k.succ).val - (b k.succ:ℚ)*(x 0).val

variable {Q : Fin (d+1) → ℕ} {b : Fin (d+1) → ℤ}

theorem roots_inj (h : Function.Injective (fun u : Fin (d+1) → ℕ => ∏ i, Q i ^ u i)) :
    Function.Injective (roots (L:=L) Q) := by
  intro x y he
  have hu : (fun i => (x i).val) = (fun i => (y i).val) := by
    apply h
    unfold roots at he
    exact_mod_cast he
  exact funext fun i => Fin.ext (congrFun hu i)

theorem roots_small (hq : ∀ i, Q i ≤ 2^B) (x : Index d L) :
    Small (roots Q x) ((d+1)*B*L) := by
  have hs := Small.prod (e:=fun _ => B*L) (f:=fun i => (Q i:ℚ)^(x i).val) fun i =>
    ((Small.of_nat (hq i)).pow _).mono (Nat.mul_le_mul_left B (x i).isLt.le)
  simpa only [roots,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_assoc] using hs

theorem direction_small (hb : ∀ i, |b i| ≤ 2^W) (hl : L ≤ W) (hw : 1 ≤ W)
    (x : Index d L) (k : Fin d) : Small (direction b x k) (3*W) := by
  have h1 (i) : Small (b i:ℚ) W := ⟨_,rfl,hb i⟩
  have h2 (i) : Small ((x i).val:ℚ) W :=
    Small.of_nat ((x i).isLt.le.trans (hl.trans Nat.lt_two_pow_self.le))
  exact (((h1 0).mul (h2 k.succ)).sub ((h1 k.succ).mul (h2 0))).mono (by omega)

theorem root_ne (hq : ∀ i, Q i ≠ 0) (x : Index d L) : roots Q x ≠ 0 :=
  prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (by exact_mod_cast hq i)

variable [Fact p.Prime]

theorem loss_small {z : ℤ} (hne : z ≠ 0) (hz : |z| ≤ 2^W) :
    padicValInt p z ≤ W := by
  have hd := (padicValInt_dvd_iff (p:=p) (padicValInt p z) z).mpr (Or.inr le_rfl)
  have hmin := Int.le_of_dvd (abs_pos.mpr hne) ((dvd_abs _ _).mpr hd)
  have hp : (2:ℤ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
  by_contra! ht
  exact (not_lt.mpr (hmin.trans hz))
    ((pow_lt_pow_right₀ (by decide : (1:ℤ)<2) ht).trans_le (by gcongr))

theorem relation (l : Fin (d+1) → ℚ) (x : Index d L)
    (h : ValGe p (2*(m:ℤ)) (∑ i, (b i:ℚ) * l i)) :
    ValGe p (2*(m:ℤ)) ((b 0:ℚ)*(∑ i, ((x i).val:ℚ)*l i) -
      ∑ k : Fin d, direction b x k * l k.succ) := by
  convert h.lmul0 (valGe_nat_zero (x 0).val) using 1
  rw [Fin.sum_univ_succ,Fin.sum_univ_succ (fun i => (b i:ℚ)*l i)]
  simp only [direction,sub_mul,mul_assoc,sum_sub_distrib,← mul_sum]
  simp_rw [mul_left_comm (b _ : ℚ) ((x 0).val:ℚ)]
  simp only [← mul_sum]
  ring


theorem data_from_logs (hQ : ∀ i, ValGe p 3 ((Q i:ℚ)-1)) (hq : ∀ i, Q i ≤ 2^B)
    (hb : ∀ i, |b i| ≤ 2^W) (hl : L ≤ W) (hw : 1 ≤ W) (hne : b 0 ≠ 0)
    (h : ValGe p (2*(m:ℤ)) (∑ i, (b i:ℚ) * truncLog m ((Q i:ℚ)-1))) :
    ∃ a, Nonempty (Interpolation p m W (roots (L:=L) Q) a (direction b)) := by
  let l i := truncLog m ((Q i:ℚ)-1)
  refine ⟨fun x => ∑ i, ((x i).val:ℚ)*l i,⟨⟨b 0, fun k => l k.succ, hne,
    loss_small hne (hb 0), fun x k => (direction_small hb hl hw x k).integral,
    fun x => (roots_small hq x).integral,
    fun x => models_prod m hQ (fun i => (x i).val),fun x => relation l x h⟩⟩⟩

end SmoothConvergents.Fixed

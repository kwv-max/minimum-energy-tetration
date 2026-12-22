import TetrationEnergy.Single.RealFixed.Clip

/-! A finite stopping identity controls the last Taylor coefficient. -/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.RealFixed
open Real Finset

variable {L : ℝ} (b : Param L) {n : ℕ} {d : ℕ → ℝ}

def unitRow (d : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1
  | i+1 => d i

def FitsRows (t : ℝ) (n : ℕ) (d : ℕ → ℝ) : Prop :=
  ∀ i < n+1, unitRow d i =
    source t i + ∑ j ∈ range (n+1), col t j i * d j

theorem balance {t : ℝ} (h : FitsRows t n d) :
    (1-exitMass t (n+1) n)*d n =
       (1-∑ i ∈ range (n+1), source t i) +
           ∑ j ∈ range n, exitMass t (n+1) j * d j := by
  have he : ∑ i ∈ range (n+1), unitRow d i = ∑ i ∈ range (n+1),
      (source t i + ∑ j ∈ range (n+1), col t j i * d j) :=
    sum_congr rfl (fun i hi => h i (mem_range.mp hi))
  rw [sum_range_succ' (unitRow d), sum_add_distrib,sum_comm] at he
  simp only [unitRow,← sum_mul] at he
  simp_rw [exitMass,sub_mul,one_mul]
  rw [sum_sub_distrib]
  rw [sum_range_succ (f:=fun j => (∑ i ∈ range (n+1), col t j i) * d j)] at he
  linarith only [he]

private theorem weighted_rows (h : FitsRows b.t n d) :
    ∑ j ∈ range n, ((j:ℝ)+1)^3 * |d j| ≤
    (∑ i ∈ range (n+1), (i:ℝ)^3 * |source b.t i|) +
    ∑ j ∈ range (n+1), (∑ i ∈ range (n+1), (i:ℝ)^3 * col b.t j i) * |d j| := by
  have hu : ∑ i ∈ range (n+1), (i:ℝ)^3 * |unitRow d i| =
      ∑ j ∈ range n, ((j:ℝ)+1)^3 * |d j| := by
    rw [sum_range_succ']
    simp [unitRow]
  rw [← hu]
  simp_rw [sum_mul,mul_assoc]
  rw [sum_comm (s:=range (n+1)) (t:=range (n+1)),← sum_add_distrib]
  refine sum_le_sum fun i hi => ?_
  rw [← mul_sum,← mul_add,h i (mem_range.mp hi)]
  refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans
    (add_le_add le_rfl ?_)) (by positivity)
  refine (abs_sum_le_sum_abs _ _).trans_eq ?_
  exact sum_congr rfl fun j _ => by rw [abs_mul,abs_of_nonneg (b.col_nonneg j i)]

private theorem top_bound (h : FitsRows b.t n d) :
    ((n:ℝ)+1)^3 * ((1-exitMass b.t (n+1) n) * |d n|) ≤
    (budget b.t - ∑ i ∈ range (n+1), (i:ℝ)^3 * |source b.t i|) +
      ((n:ℝ)+1)^3 * ∑ j ∈ range n, exitMass b.t (n+1) j * |d j| := by
  have h0 : 0 ≤ 1-exitMass b.t (n+1) n := sub_nonneg.mpr (b.exit_le _ _)
  have he := congrArg abs (balance h)
  rw [abs_mul,abs_of_nonneg h0] at he
  have hi := (he.le.trans (abs_add_le _ _)).trans
    (add_le_add le_rfl (abs_sum_le_sum_abs _ _))
  simp only [abs_mul,abs_of_nonneg (b.exit_nn _ _)] at hi
  have hu := mul_le_mul_of_nonneg_left hi (by positivity : 0 ≤ ((n:ℝ)+1)^3)
  rw [mul_add] at hu
  have hb := b.source_exit (n+1)
  push_cast at hb
  exact hu.trans (add_le_add hb le_rfl)

theorem Param.stopped (h : FitsRows b.t n d) :
    ∑ j ∈ range (n+1), loss b.t (n+1) j * |d j| ≤ budget b.t := by
  have hl := weighted_rows b h
  have ht := top_bound b h
  rw [sum_range_succ (f:=fun j => loss b.t (n+1) j * |d j|)]
  rw [sum_range_succ (f:=fun j => (∑ i ∈ range (n+1), (i:ℝ)^3 * col b.t j i) * |d j|)] at hl
  simp only [loss,cut,sub_mul,add_mul,sum_sub_distrib,sum_add_distrib,
    Nat.cast_add,Nat.cast_one,mul_assoc,← mul_sum] at *
  linarith only [hl,ht]

theorem Param.coeff_bound (h : FitsRows b.t n d) :
    (∑ j ∈ range (n+1), ((j:ℝ)+1)*|d j|) ≤ budget b.t :=
  (sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (b.loss_linear (n+1) j)
    (abs_nonneg _)).trans (b.stopped h)

theorem Param.last_bound (h : FitsRows b.t n d) :
    ((n:ℝ)+1)^2 * |d n| ≤ budget b.t := by
  refine (mul_le_mul_of_nonneg_right (b.loss_last n) (abs_nonneg (d n))).trans
    (le_trans ?_ (b.stopped h))
  exact single_le_sum (f:=fun j => loss b.t (n+1) j * |d j|)
    (fun j _ => mul_nonneg ((by positivity : (0:ℝ) ≤ (j:ℝ)+1).trans
      (b.loss_linear _ _)) (abs_nonneg _)) (mem_range.mpr (Nat.lt_succ_self n))

end TetrationEnergy.Single.RealFixed

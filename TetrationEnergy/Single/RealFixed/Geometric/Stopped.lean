import TetrationEnergy.Single.RealFixed.Geometric.Moments

/-! Balance at the absorbing state and the last exponential moment. -/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.RealFixed
open Real Finset


variable {L s : ℝ} (b : Param L) {n : ℕ} {d : ℕ → ℝ}

private theorem exp_rows (hs : 1 ≤ s) (h : FitsRows b.t n d) :
    ∑ j ∈ range n, s^(j+1) * |d j| ≤
    (∑ i ∈ range (n+1), s^i * |source b.t i|) +
    ∑ j ∈ range (n+1), (∑ i ∈ range (n+1), s^i * col b.t j i) * |d j| := by
  have h0 := zero_le_one.trans hs
  have hu : ∑ i ∈ range (n+1), s^i * |unitRow d i| =
      1 + ∑ j ∈ range n, s^(j+1) * |d j| := by
    rw [sum_range_succ']
    simp [unitRow,add_comm]
  refine le_trans (le_add_of_nonneg_left zero_le_one) ?_
  rw [← hu]
  simp_rw [sum_mul,mul_assoc]
  rw [sum_comm (s:=range (n+1)) (t:=range (n+1)),← sum_add_distrib]
  refine sum_le_sum fun i hi => ?_
  rw [← mul_sum,← mul_add,h i (mem_range.mp hi)]
  refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans
    (add_le_add le_rfl ?_)) (by positivity)
  refine (abs_sum_le_sum_abs _ _).trans_eq ?_
  exact sum_congr rfl fun j _ => by rw [abs_mul,abs_of_nonneg (b.col_nonneg j i)]

private theorem exp_top (hs : 1 ≤ s) (h : FitsRows b.t n d) :
    s^(n+1) * ((1-exitMass b.t (n+1) n) * |d n|) ≤
    (expoBudget b.t s - ∑ i ∈ range (n+1), s^i * |source b.t i|) +
      s^(n+1) * ∑ j ∈ range n, exitMass b.t (n+1) j * |d j| := by
  have hs' := zero_le_one.trans hs
  have h0 : 0 ≤ 1-exitMass b.t (n+1) n := sub_nonneg.mpr (b.exit_le _ _)
  have he := congrArg abs (balance h)
  rw [abs_mul,abs_of_nonneg h0] at he
  have hi := (he.le.trans (abs_add_le _ _)).trans
    (add_le_add le_rfl (abs_sum_le_sum_abs _ _))
  simp only [abs_mul,abs_of_nonneg (b.exit_nn _ _)] at hi
  have hu := mul_le_mul_of_nonneg_left hi (by positivity : 0 ≤ s^(n+1))
  rw [mul_add] at hu
  have hb := b.expo_exit hs (n+1)
  exact hu.trans (add_le_add hb le_rfl)

theorem Param.exp_stopped (hs : 1 ≤ s) (h : FitsRows b.t n d) :
    ∑ j ∈ range (n+1), expoLoss b.t s (n+1) j * |d j| ≤ expoBudget b.t s := by
  have hl := exp_rows b hs h
  have ht := exp_top b hs h
  rw [sum_range_succ (f:=fun j => expoLoss b.t s (n+1) j * |d j|)]
  rw [sum_range_succ (f:=fun j => (∑ i ∈ range (n+1), s^i * col b.t j i) * |d j|)] at hl
  simp only [expoLoss,sub_mul,add_mul,sum_sub_distrib,sum_add_distrib,
    mul_assoc,← mul_sum] at *
  linarith only [hl,ht]


theorem Param.exp_stopped_subset (hs : 1 < s) (he : b.F s = s) (h : FitsRows b.t n d)
    {S : Finset ℕ} (hS : S ⊆ range (n+1)) :
    ∑ j ∈ S, expoLoss b.t s (n+1) j * |d j| ≤ expoBudget b.t s := by
  have h0 := zero_lt_one.trans hs
  have h1 := sub_pos.mpr hs
  refine le_trans (sum_le_sum_of_subset_of_nonneg hS ?_) (b.exp_stopped hs.le h)
  exact fun i _ _ => mul_nonneg ((show 0 ≤ (s-1)*s^i/((i:ℝ)+1) by positivity).trans
    (b.expo_loss hs he (n+1) i)) (abs_nonneg _)

end TetrationEnergy.Single.RealFixed

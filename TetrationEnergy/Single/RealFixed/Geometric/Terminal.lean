import TetrationEnergy.Single.RealFixed.Geometric.Stopped

/-! A uniform chance of remaining below the last row gives the full exponential scale at the top. -/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.RealFixed
open Real Finset


variable {L s : ℝ} (p : Param L) {n m : ℕ}

theorem Param.last_exit (hn : 1 ≤ n) :
    exitMass p.t (n+1) n ≤ (1+p.t)/2 := by
  have h := ((hasSum_nat_add_iff' (n+1)).mpr (p.col_sum n)).mul_left ((n+1:ℕ):ℝ)
  have g := (hasSum_nat_add_iff' (n+1)).mpr (p.first_sum n)
  have hm := hasSum_le (fun i =>
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_add_left (n+1) i))
      (p.col_nonneg n (i+(n+1)))) h g
  have hp : 0 ≤ ∑ i ∈ range (n+1), (i:ℝ) * col p.t n i :=
    sum_nonneg fun i _ => mul_nonneg (Nat.cast_nonneg _) (p.col_nonneg _ _)
  have hb : bonus p.t n ≤ 1 := by
    unfold bonus
    rw [div_le_one (mul_pos p.pos (p.weight_pos _)),p.denom]
    linarith
  unfold exitMass
  apply le_of_mul_le_mul_left _ (show 0 < ((n+1:ℕ):ℝ) by positivity)
  refine (hm.trans (sub_le_self _ hp)).trans ?_
  rw [first,Nat.cast_add_one]
  have h1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  nlinarith only [hb,mul_nonneg (sub_nonneg.mpr p.small) (sub_nonneg.mpr h1)]

theorem Param.terminal_loss (hs : 1 < s) (hn : 1 ≤ n) :
    ((s-1)*(1-p.t)/2)*s^n ≤ expoLoss p.t s (n+1) n := by
  have h0 := zero_lt_one.trans hs
  have h1 := sub_pos.mpr hs
  have hm : (∑ i ∈ range (n+1), s^i * col p.t n i) ≤
      s^n * (1-exitMass p.t (n+1) n) := by
    rw [exitMass,sub_sub_cancel,mul_sum]
    exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ hs.le (Nat.le_of_lt_succ (mem_range.mp hi))) (p.col_nonneg _ _)
  have he := mul_le_mul_of_nonneg_left (p.last_exit hn)
    (show 0 ≤ (s-1)*s^n by positivity)
  rw [expoLoss,pow_succ]
  linarith only [hm,he]

def expCost (t s : ℝ) := expoBudget t s / ((s-1)*(1-t)/2)

theorem Param.expCost_nn (hs : 1 < s) : 0 ≤ expCost p.t s := by
  have h := sub_nonneg.mpr p.small
  have h' := sub_pos.mpr hs
  exact div_nonneg (expoBudget_nn _ (zero_le_one.trans hs.le)) (by positivity)

theorem Param.terminal_bound (ht : p.t < 1) (hs : 1 < s) (he : p.F s = s) (hn : 1 ≤ n) :
    s^n * (scaleTop p.t n * |lead n L|) ≤ expCost p.t s := by
  have hh := p.exp_stopped_subset hs he (p.poly_rows n)
    (S:={n}) (singleton_subset_iff.mpr (mem_range.mpr (Nat.lt_succ_self n)))
  simp only [sum_singleton,coeffs,p.top_coord] at hh
  have hv := (mul_le_mul_of_nonneg_right (p.terminal_loss hs hn)
    (abs_nonneg (coord p.t (polyData n L) n))).trans
      (by rw [p.top_coord]; exact hh : _ ≤ expoBudget p.t s)
  have h1 := sub_pos.mpr hs
  have h2 := sub_pos.mpr ht
  rw [p.top_coord,mul_assoc] at hv
  rw [expCost,le_div_iff₀ (by positivity),mul_comm]
  exact hv

end TetrationEnergy.Single.RealFixed

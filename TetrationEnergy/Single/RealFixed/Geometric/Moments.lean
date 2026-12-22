import TetrationEnergy.Single.RealFixed.Generating

/-! Exponential moments up to the second positive fixed point. -/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.RealFixed
open Real Finset


variable {L x s : ℝ} (p : Param L)

theorem weighted_eval (t x s : ℝ) :
    HasSum (fun i => s^i * (weight t i * mass x i))
      ((1 + slope t * (x*s)) * exp (x*(s-1))) := by
  have h := ((mass_sum (x*s)).add ((moment1 (x*s)).mul_left (slope t))).mul_right
    (exp (x*(s-1)))
  refine h.congr_fun fun i => ?_
  have he : mass (x*s) i * exp (x*(s-1)) = s^i * mass x i := by
    rw [mass,mass,mul_pow,mul_right_comm,← exp_add,
      show -(x*s)+x*(s-1) = -x by ring]
    ring
  rw [add_mul,mul_assoc,mul_assoc (i:ℝ),he,weight]
  ring

def expoBudget (t s : ℝ) := ∑' i : ℕ, s^i * |source t i|

theorem expoBudget_sum (t : ℝ) (hs : 0 ≤ s) :
    HasSum (fun i => s^i * |source t i|) (expoBudget t s) := by
  apply Summable.hasSum
  have h := ((weighted_eval t (-t) s).div_const t).summable.norm
  simpa only [Real.norm_eq_abs,source,mul_div_assoc,abs_mul,abs_of_nonneg (pow_nonneg hs _)] using h

theorem expoBudget_nn (t : ℝ) (hs : 0 ≤ s) : 0 ≤ expoBudget t s :=
  tsum_nonneg fun i => by positivity

theorem Param.expo_exit (hs : 1 ≤ s) (k : ℕ) :
    s^k * |1-∑ i ∈ range k, source p.t i| ≤
    expoBudget p.t s - ∑ i ∈ range k, s^i * |source p.t i| := by
  have h := ((hasSum_nat_add_iff' k).mpr p.source_sum).mul_left (s^k)
  have h0 := zero_le_one.trans hs
  have g := ((hasSum_nat_add_iff' k).mpr (expoBudget_sum p.t h0))
  rw [← abs_of_nonneg (pow_nonneg h0 k), ← abs_mul, ← Real.norm_eq_abs]
  refine h.norm_le_of_bounded g fun i => ?_
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (pow_nonneg h0 k)]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hs (Nat.le_add_left _ _)) (abs_nonneg _)

def expoLoss (t s : ℝ) (k j : ℕ) :=
  s^(j+1) - ((∑ i ∈ range k, s^i * col t j i) + s^k * exitMass t k j)

theorem Param.expo_col (he : p.F s = s) (j : ℕ) :
    HasSum (fun i => s^i * col p.t j i)
      (s^(j+1) - (s-1)*s^j/(1+(1-p.t)*j)) := by
  have ht := p.pos
  have hv := ((weighted_eval p.t (p.t*j) s).div_const (p.t * weight p.t (j+1)))
  have hh : 0 < 1+(1-p.t)*(j:ℝ) := by
    rw [← p.denom]
    exact mul_pos p.pos (p.weight_pos _)
  rw [show exp (p.t*j*(s-1)) = s^j by
    rw [show p.t*j*(s-1) = (j:ℝ)*(p.t*(s-1)) by ring,exp_nat_mul]
    exact congrArg (· ^ j) he] at hv
  have hm : (1+slope p.t*(p.t*j*s))*s^j/(p.t*weight p.t (j+1)) =
      s^(j+1) - (s-1)*s^j/(1+(1-p.t)*j) := by
    rw [p.denom,pow_succ]
    unfold slope
    field_simp
    ring
  rw [hm] at hv
  exact hv.congr_fun fun i => by unfold col; ring

set_option maxHeartbeats 400000 in
theorem Param.expo_loss (hs : 1 < s) (he : p.F s = s) (k j : ℕ) :
    (s-1)*s^j/((j:ℝ)+1) ≤ expoLoss p.t s k j := by
  have h := ((hasSum_nat_add_iff' k).mpr (p.col_sum j)).mul_left (s^k)
  have g := ((hasSum_nat_add_iff' k).mpr (p.expo_col he j))
  have hh := hasSum_le (fun i => mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ hs.le (Nat.le_add_left k i)) (p.col_nonneg j (i+k))) h g
  have h0 := zero_lt_one.trans hs
  have hc := sub_pos.mpr hs
  have hp : 0 < 1+(1-p.t)*(j:ℝ) := by
    rw [← p.denom]
    exact mul_pos p.pos (p.weight_pos _)
  refine le_trans (div_le_div_of_nonneg_left (mul_nonneg hc.le (pow_nonneg h0.le j)) hp
    (show 1+(1-p.t)*(j:ℝ) ≤ j+1 by nlinarith [p.pos,Nat.cast_nonneg (α:=ℝ) j])) ?_
  unfold expoLoss exitMass
  linarith only [hh]

end TetrationEnergy.Single.RealFixed

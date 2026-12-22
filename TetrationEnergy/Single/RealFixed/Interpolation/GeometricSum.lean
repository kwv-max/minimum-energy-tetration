import TetrationEnergy.Single.RealFixed.Shape.Gap

/-! Two finite geometric-sum estimates, including the neutral multiplier. -/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.RealFixed
open Real Set Filter Topology Welding Recover


open Finset
variable {μ v : ℝ}

def runSum (μ : ℝ) (m : ℕ) := ∑ i ∈ range m, μ^i

theorem runSum_succ (μ : ℝ) (m : ℕ) : runSum μ (m+1) = runSum μ m + μ^m :=
  sum_range_succ _ _

theorem runSum_pos (hμ : 0 < μ) (m : ℕ) : 0 < runSum μ (m+1) := by
  rw [runSum_succ]
  exact add_pos_of_nonneg_of_pos (sum_nonneg fun _ _ => (pow_pos hμ _).le) (pow_pos hμ _)

theorem runSum_reflect (hμ : 0 < μ) (m : ℕ) :
    ((m:ℝ)+1)^2 * μ^m ≤ runSum μ (m+1)^2 := by
  have h := Real.sum_sqrt_mul_sqrt_le (range (m+1))
    (fun i => (pow_pos hμ i).le) (fun i => (pow_pos hμ (m+1-1-i)).le)
  have he (i : ℕ) (hi : i ∈ range (m+1)) : √(μ^i)*√(μ^(m+1-1-i)) = √(μ^m) := by
    rw [← Real.sqrt_mul (pow_pos hμ _).le,← pow_add]
    rw [show i+(m+1-1-i)=m by have := mem_range.mp hi; omega]
  rw [sum_congr rfl he,sum_range_reflect (fun i => μ^i),← runSum,Real.mul_self_sqrt
    (runSum_pos hμ m).le,sum_const,card_range,nsmul_eq_mul,Nat.cast_add_one] at h
  have hs := pow_le_pow_left₀ (by positivity) h 2
  rwa [mul_pow,Real.sq_sqrt (pow_pos hμ _).le] at hs

theorem quadratic_drop (hv : 0 ≤ v) :
    v-v^2/2 ≤ 1 - exp (-v) := by
  let f := fun t : ℝ => (1-t+t^2/2)*exp t
  have hd (t : ℝ) : HasDerivAt f (t^2/2*exp t) t := by
    have h := hasDerivAt_id' t
    have hh := ((h.const_sub 1).add ((h.pow 2).div_const 2)).mul (hasDerivAt_exp t)
    convert hh using 1 <;> first | rfl | (simp only [Pi.add_apply,Pi.pow_apply]; ring)
  have hm : Monotone f := by
    apply monotone_of_deriv_nonneg (fun t => (hd t).differentiableAt)
    intro t
    rw [(hd t).deriv]
    positivity
  have hh := hm hv
  rw [show f 0 = 1 by simp [f]] at hh
  rw [le_sub_comm,exp_neg,← one_div,div_le_iff₀ (exp_pos _)]
  unfold f at hh
  linarith only [hh]

end TetrationEnergy.Single.RealFixed

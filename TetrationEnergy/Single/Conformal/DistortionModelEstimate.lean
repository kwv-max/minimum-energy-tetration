import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Quantitative approximation of the normalized model by the exponential

Twisting f′ by exp(−z) gives a differential inequality with a small
coefficient. Applying the mean value inequality first at a maximum point
and then throughout the disk controls both f′ and f.
-/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Orbit
open Set Metric Complex
variable {f H : ℂ → ℂ}

private def twist (f : ℂ → ℂ) (z : ℂ) := deriv f z * exp (-z)

private theorem twist_deriv (hf : Differentiable ℂ f)
    (he : ∀ z, deriv (deriv f) z = H z * deriv f z) (z : ℂ) :
    HasDerivAt (twist f) ((H z - 1) * twist f z) z := by
  refine ((hf.deriv z).hasDerivAt.mul (hasDerivAt_id' z).neg.cexp).congr_deriv ?_
  rw [he,twist,Pi.neg_apply]
  ring

private theorem twist_bound (hf : Differentiable ℂ f) (hf₁ : deriv f 0 = 1)
    (he : ∀ z, deriv (deriv f) z = H z * deriv f z)
    (hb : ∀ z ∈ closedBall (0:ℂ) 8, ‖H z - 1‖ ≤ (1:ℝ)/10^10) :
    ∀ z ∈ closedBall (0:ℂ) 8, ‖twist f z - 1‖ ≤ (16:ℝ)/10^10 := by
  let S := closedBall (0:ℂ) 8
  have hd := twist_deriv hf he
  have hc : ContinuousOn (fun z => ‖twist f z‖) S :=
    fun z _ => (hd z).continuousAt.norm.continuousWithinAt
  have h₀ : (0:ℂ) ∈ S := mem_closedBall_self (by norm_num)
  obtain ⟨u,hu,hm⟩ := (isCompact_closedBall (0:ℂ) 8).exists_isMaxOn ⟨0,h₀⟩ hc
  have h₁ (z : ℂ) (hz : z ∈ S) : ‖deriv (twist f) z‖ ≤ (1:ℝ)/10^10 * ‖twist f u‖ := by
    rw [(hd z).deriv, norm_mul]
    exact mul_le_mul (hb _ hz) (hm hz) (norm_nonneg _) (by norm_num)
  have h₂ (z : ℂ) (hz : z ∈ S) : ‖twist f z - 1‖ ≤ (1:ℝ)/10^10 * ‖twist f u‖ * 8 := by
    have h := (convex_closedBall (0:ℂ) 8).norm_image_sub_le_of_norm_deriv_le
      (fun w _ => (hd w).differentiableAt) h₁ h₀ hz
    rw [show twist f 0 = 1 by simp [twist,hf₁],sub_zero] at h
    exact h.trans (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hz) (by positivity))
  have hm' : ‖twist f u‖ ≤ 2 := by
    have h := norm_le_norm_sub_add (twist f u) 1
    rw [norm_one] at h
    linarith only [h,h₂ u hu]
  exact fun z hz => le_trans (h₂ z hz) (by linarith only [hm'])

private theorem exp8 (z : ℂ) (hz : z ∈ closedBall (0:ℂ) 8) : ‖exp z‖ ≤ (3:ℝ)^8 := by
  rw [norm_exp]
  apply (Real.exp_le_exp.mpr ((re_le_norm z).trans (mem_closedBall_zero_iff.mp hz))).trans
  rw [show (8:ℝ) = ↑(8:ℕ)*1 by norm_num,Real.exp_nat_mul]
  exact pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_three.le _

theorem model_derivative_bound (hf : Differentiable ℂ f) (hf₁ : deriv f 0 = 1)
    (he : ∀ z, deriv (deriv f) z = H z * deriv f z)
    (hb : ∀ z ∈ closedBall (0:ℂ) 8, ‖H z - 1‖ ≤ (1:ℝ)/10^10)
    (z : ℂ) (hz : z ∈ closedBall (0:ℂ) 8) :
    ‖deriv f z - exp z‖ ≤ 0.0001 := by
  have ht : deriv f z - exp z = (twist f z - 1) * exp z := by
    rw [twist,sub_mul,mul_assoc,← exp_add,neg_add_cancel,exp_zero,mul_one,one_mul]
  rw [ht,norm_mul]
  exact (mul_le_mul (twist_bound hf hf₁ he hb _ hz) (exp8 z hz)
    (norm_nonneg _) (by norm_num)).trans (by norm_num)

theorem model_value_bound (hf : Differentiable ℂ f) (hf₀ : f 0 = 0)
    (hd : ∀ z ∈ closedBall (0:ℂ) 8, ‖deriv f z - exp z‖ ≤ 0.0001)
    (z : ℂ) (hz : z ∈ closedBall (0:ℂ) 8) :
    ‖f z - (exp z - 1)‖ ≤ 0.001 := by
  let g := fun z => f z - (exp z - 1)
  have hg (w : ℂ) : HasDerivAt g (deriv f w - exp w) w :=
    (hf w).hasDerivAt.sub ((hasDerivAt_exp w).sub_const 1)
  have h := (convex_closedBall (0:ℂ) 8).norm_image_sub_le_of_norm_deriv_le
    (C := 0.0001) (fun w _ => (hg w).differentiableAt)
    (fun w hw => by rw [(hg w).deriv]; exact hd w hw)
    (mem_closedBall_self (by norm_num)) hz
  rw [show g 0 = 0 by simp [g,hf₀],sub_zero,sub_zero] at h
  exact h.trans (by linarith only [mem_closedBall_zero_iff.mp hz])

end TetrationEnergy.Single.Orbit

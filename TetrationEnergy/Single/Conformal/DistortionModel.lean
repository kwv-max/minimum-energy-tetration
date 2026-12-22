import TetrationEnergy.Single.Conformal.DistortionModelEstimate
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Noninjectivity of the normalized model

The exponential approximation on the disk of radius 8 forces a second
zero in the closed disk of radius 0.1 around 2πi. There, z ↦ z − f(z)
is a contraction. No zero-counting principle or branch choice is needed.
-/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Orbit
open Set Metric Complex
open scoped Real NNReal
variable {f H : ℂ → ℂ}

private theorem zero_of_contraction {c : ℂ} (hf : Differentiable ℂ f)
    (hv : ‖f c‖ ≤ 0.001) (hd : ∀ z ∈ closedBall c 0.1, ‖1 - deriv f z‖ ≤ 0.5) :
    ∃ z ∈ closedBall c 0.1, f z = 0 := by
  let S := closedBall c 0.1
  let F := fun z => z - f z
  have hF (z : ℂ) : HasDerivAt F (1 - deriv f z) z :=
    (hasDerivAt_id' z).sub (hf z).hasDerivAt
  have hl (x : ℂ) (hx : x ∈ S) (y : ℂ) (hy : y ∈ S) :
      dist (F x) (F y) ≤ 0.5 * dist x y := by
    rw [dist_eq_norm,dist_eq_norm]
    exact (convex_closedBall c 0.1).norm_image_sub_le_of_norm_deriv_le
      (fun z _ => (hF z).differentiableAt)
      (fun z hz => by rw [(hF z).deriv]; exact hd z hz) hy hx
  have hc : c ∈ S := mem_closedBall_self (by norm_num)
  have h₀ : dist (F c) c ≤ 0.001 := by
    rw [dist_eq_norm,show F c = c - f c from rfl,sub_right_comm,sub_self,zero_sub,norm_neg]
    exact hv
  have hm : MapsTo F S S := by
    intro z hz
    change dist (F z) c ≤ 0.1
    apply (dist_triangle _ (F c) _).trans
    have hz' : dist z c ≤ 0.1 := hz
    linarith only [hl _ hz _ hc,h₀,hz']
  let k : ℝ≥0 := ⟨0.5, by norm_num⟩
  have hk : ContractingWith k (hm.restrict F S S) := by
    refine ⟨show (0.5:ℝ) < 1 by norm_num,hm.lipschitzOnWith_iff_restrict.mp ?_⟩
    rw [lipschitzOnWith_iff_dist_le_mul]
    exact hl
  obtain ⟨z,hz,he,-⟩ := ContractingWith.exists_fixedPoint' isClosed_closedBall.isComplete
    hm hk hc (edist_ne_top _ _)
  change z - f z = z at he
  exact ⟨z,hz,sub_eq_self.mp he⟩

theorem model_second_zero (hf : Differentiable ℂ f) (hf₀ : f 0 = 0)
    (hd : ∀ z ∈ closedBall (0:ℂ) 8, ‖deriv f z - exp z‖ ≤ 0.0001) :
    ∃ z ∈ ball (0:ℂ) 8, z ≠ 0 ∧ f z = 0 := by
  let c : ℂ := 2*π*I
  have hc : ‖c‖ = 2*π := by
    rw [show c = 2*π*I from rfl,norm_mul,norm_mul,Complex.norm_ofNat,norm_I,mul_one,
      norm_real,Real.norm_of_nonneg Real.pi_pos.le]
  have hm (z : ℂ) (hz : z ∈ closedBall c 0.1) : z ∈ ball (0:ℂ) 8 := by
    rw [mem_ball_zero_iff]
    rw [mem_closedBall,dist_eq_norm] at hz
    linarith only [hz,hc,Real.pi_lt_d2,norm_le_norm_sub_add z c]
  have he : exp c = 1 := exp_two_pi_mul_I
  have hv := model_value_bound hf hf₀ hd c
    (ball_subset_closedBall (hm c (mem_closedBall_self (by norm_num))))
  rw [he,sub_self,sub_zero] at hv
  have hl (z : ℂ) (hz : z ∈ closedBall c 0.1) : ‖1 - deriv f z‖ ≤ 0.5 := by
    have hz' : ‖z-c‖ ≤ 0.1 := by rwa [← dist_eq_norm]
    have ht := norm_exp_sub_one_le (hz'.trans (by norm_num))
    rw [exp_sub,he,div_one] at ht
    rw [norm_sub_rev]
    apply (norm_sub_le_norm_sub_add_norm_sub (deriv f z) (exp z) 1).trans
    linarith only [hd z (ball_subset_closedBall (hm _ hz)),ht,hz']
  obtain ⟨z,hz,h₀⟩ := zero_of_contraction hf hv hl
  refine ⟨z,hm _ hz,?_,h₀⟩
  rintro rfl
  rw [mem_closedBall,dist_zero_left,hc] at hz
  linarith only [hz,Real.pi_gt_three]

theorem model_contradiction (hf : Differentiable ℂ f) (hf₀ : f 0 = 0)
    (hf₁ : deriv f 0 = 1) (he : ∀ z, deriv (deriv f) z = H z * deriv f z)
    (hb : ∀ z ∈ closedBall (0:ℂ) 8, ‖H z - 1‖ ≤ (1:ℝ)/10^10)
    (hi : InjOn f (ball (0:ℂ) 10)) : False := by
  obtain ⟨z,hz,hn,heq⟩ := model_second_zero hf hf₀ (model_derivative_bound hf hf₁ he hb)
  exact hn (hi (ball_subset_ball (by norm_num : (8:ℝ) ≤ 10) hz)
    (mem_ball_self (by norm_num)) (heq.trans hf₀.symm))

end TetrationEnergy.Single.Orbit

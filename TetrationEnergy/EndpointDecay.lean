import TetrationEnergy.EndpointJets
import TetrationEnergy.RimTransfer

/-! 양쪽 끝점의 다항식으로 만든 오차와 중심 다항식의 오차를 분리한다. -/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Jets
open Set Metric Filter Topology Sector

theorem flat_decay {F : ℂ → ℂ} {A R : ℝ} {k : ℕ} (hd : Differentiable ℂ F)
    (h0 : ∀ n < k, iteratedDeriv n F 0 = 0) (hr : 0 < R)
    (ha : ∀ z ∈ sphere (0:ℂ) R, ‖F z‖ ≤ A)
    {z : ℂ} (hz : z ∈ closedBall (0:ℂ) (R/2)) :
    ‖F z‖ ≤ A / Real.exp (k * Real.log 2) := by
  have hf := hd.analyticAt 0
  obtain ⟨g,hg,he⟩ := (natCast_le_analyticOrderAt hf).mp
    ((natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hf).mpr h0)
  simp only [sub_zero,smul_eq_mul] at he
  let G := fun w : ℂ => if w = 0 then g w else F w / w^k
  have hG : Differentiable ℂ G := by
    intro w
    by_cases hw : w = 0
    · subst w
      apply hg.differentiableAt.congr_of_eventuallyEq
      filter_upwards [he] with v hv
      by_cases h : v = 0
      · simp [G,h]
      simp only [G,if_neg h,hv]
      exact mul_div_cancel_left₀ _ (pow_ne_zero k h)
    · apply ((hd w).div ((differentiableAt_id.pow k)) (pow_ne_zero k hw)).congr_of_eventuallyEq
      filter_upwards [isOpen_ne.mem_nhds hw] with v hv
      exact if_neg hv
  have eq (w : ℂ) : F w = w^k * G w := by
    by_cases hw : w = 0
    · subst w
      simpa [G] using he.self_of_nhds
    simp only [G,if_neg hw]
    exact (mul_div_cancel₀ _ (pow_ne_zero _ hw)).symm
  have bound : ∀ w ∈ frontier (closedBall (0:ℂ) R), ‖G w‖ ≤ A / R^k := by
    intro w hw
    have hs := frontier_closedBall_subset_sphere hw
    have hn : ‖w‖ = R := by simpa using mem_sphere.mp hs
    have ht := ha w hs
    rw [eq w,norm_mul,norm_pow,hn,mul_comm] at ht
    exact (le_div_iff₀ (pow_pos hr _)).mpr ht
  have hz' : ‖z‖ ≤ R/2 := by simpa using mem_closedBall.mp hz
  have hi : z ∈ closedBall (0:ℂ) R := mem_closedBall.mpr (by simpa using
    (hz'.trans (by linarith : R/2 ≤ R)))
  have ht := Complex.norm_le_of_forall_mem_frontier_norm_le
    isBounded_closedBall hG.differentiableOn.diffContOnCl bound (subset_closure hi)
  rw [eq z,norm_mul,norm_pow,Real.exp_nat_mul,Real.exp_log (by norm_num : (0:ℝ)<2)]
  apply (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hz' k) ht (norm_nonneg _)
    (by positivity)).trans
  rw [div_pow]
  exact le_of_eq (by field_simp)

end TetrationEnergy.Jets

import TetrationEnergy.VerticalAngle

/-! 원통에서 중심을 바꾸어 얻은 극한 함수의 강직성. 0의 함수값은 임시로 0으로 둔다. -/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Vertical
open Set Filter Topology Asymptotics

theorem cylinder_const {f : ℂ → ℂ} (h0 : f 0 = 0)
    (hd : DifferentiableOn ℂ f (univ \ {0}))
    (lo : ∀ z : ℂ, z ≠ 0 → ‖z‖ ≤ 1 → ‖f z‖ ^ 2 * ‖z‖ ≤ 1)
    (hi : ∀ z : ℂ, 1 ≤ ‖z‖ → ‖f z‖ ^ 2 ≤ ‖z‖) :
    ∀ z w : ℂ, z ≠ 0 → w ≠ 0 → f z = f w := by
  have ho : (fun z => f z - f 0) =o[𝓝[≠] (0:ℂ)] fun z => (z - 0)⁻¹ := by
    apply isLittleO_iff.mpr
    intro ε hε
    have he := Metric.ball_mem_nhds (0:ℂ) (lt_min one_pos (sq_pos_of_pos hε))
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds he] with z hz hez
    have hn : z ≠ 0 := hz
    have hs : ‖z‖ < min 1 (ε^2) := by simpa [Metric.mem_ball] using hez
    obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hs
    simp only [h0,sub_zero,norm_inv,← div_eq_mul_inv]
    rw [le_div_iff₀ (norm_pos_iff.mpr hn)]
    apply le_of_sq_le_sq _ hε.le
    rw [mul_pow,sq ‖z‖,← mul_assoc]
    exact (mul_le_of_le_one_left (norm_nonneg _) (lo z hn h₁.le)).trans h₂.le
  let F := Function.update f 0 (limUnder (𝓝[≠] (0:ℂ)) f)
  have hF : Differentiable ℂ F := differentiableOn_univ.mp
    (Complex.differentiableOn_update_limUnder_of_isLittleO univ_mem hd ho)
  have hdF : Differentiable ℂ (dslope F 0) := differentiableOn_univ.mp
    ((Complex.differentiableOn_dslope univ_mem).mpr hF.differentiableOn)
  have he (z : ℂ) (hz : z ≠ 0) : F z = f z := Function.update_of_ne hz _ _
  have ht : Tendsto (dslope F 0) (cocompact ℂ) (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    have hh := half_pos hε
    have ht' : Tendsto (fun z : ℂ => ‖z‖) (cocompact ℂ) atTop := tendsto_norm_cocompact_atTop
    filter_upwards [ht'.eventually (eventually_ge_atTop 1),
      ht'.eventually (eventually_gt_atTop (1/(ε/2)^2)),
      ht'.eventually (eventually_gt_atTop (‖F 0‖/(ε/2)))] with z h1 h2 h3
    have hp : 0 < ‖z‖ := lt_of_lt_of_le one_pos h1
    have hn := norm_pos_iff.mp hp
    have ha : ‖f z‖ ≤ ε/2 * ‖z‖ := by
      apply le_of_sq_le_sq _ (by positivity)
      apply (hi z h1).trans
      rw [mul_pow,sq ‖z‖,←mul_assoc]
      exact le_mul_of_one_le_left hp.le (by linarith [(div_lt_iff₀ (sq_pos_of_pos hh)).mp h2])
    rw [dist_zero_right,dslope_of_ne _ hn,slope_def_field,sub_zero,norm_div,
      div_lt_iff₀ hp,he z hn]
    exact (norm_sub_le _ _).trans_lt (by linarith [(div_lt_iff₀ hh).mp h3])
  have hc (z : ℂ) (hz : z ≠ 0) : f z = F 0 := by
    have eq := hdF.apply_eq_of_tendsto_cocompact z ht
    rw [dslope_of_ne _ hz,slope_def_field,sub_zero,he z hz] at eq
    exact sub_eq_zero.mp ((div_eq_zero_iff.mp eq).resolve_right hz)
  exact fun z w hz hw => (hc z hz).trans (hc w hw).symm

end TetrationEnergy.Vertical

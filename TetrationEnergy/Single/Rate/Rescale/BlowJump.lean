import TetrationEnergy.Single.Rate.Rescale.BlowJumpIdentity
import TetrationEnergy.Single.Rate.Rescale.Overlap
import TetrationEnergy.Single.Rate.Rescale.WeightLimits

/-!
# Uniform disappearance of the weighted jump

The difference within the same chart is controlled by the weighted gap.
The shift from the second chart to the first contributes only the
remainder at the common physical point in the overlap.
-/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Rate
open Set Filter Topology Real Metric
open Complex (I)

variable {L T d κ u δ ν : ℝ} {D σ z : ℂ} {X U W H S : ℂ → ℂ} {A : ℝ → ℝ}
variable {a b R C : ℝ}

theorem image_inv_deriv_bound (hx : DiskGeometry T d X) (hL : 0 < L) :
    ∃ B : ℝ, 0 < B ∧ ∀ w ∈ disk, ‖(deriv (image L X) w)⁻¹‖ ≤ B := by
  obtain ⟨F,hF,he,_⟩ := (hx.image_reciprocal hL).extension (sub_pos.mpr hx.exponent)
  obtain ⟨M,hM⟩ := (isCompact_closedBall _ _).exists_bound_of_continuousOn hF
  refine ⟨max M 1,lt_max_of_lt_right zero_lt_one,fun w hw => ?_⟩
  exact (congrArg norm (he hw)).symm.trans_le
    ((hM _ (ball_subset_closedBall hw)).trans (le_max_left _ _))

namespace EndParam
variable (p : EndParam T D X (image L X))

theorem Aligned.overlap {p : EndParam T D X (image L X)} (hz : p.Aligned z) :
    image L X (p.chart z) ∈ X '' disk ∩ (image L X) '' disk :=
  ⟨⟨p.chart (z+D),hz.2.1,hz.2.2.2.2.1.symm⟩,mem_image_of_mem _ hz.1⟩

theorem uniform_jump (h : Atlas L κ T d u δ X U W A) (hL : 0 < L)
    (hs : Profile L T d X H S) (hσ : σ*D = 2*(π:ℂ)*I) (e : Escape L κ T ν X S)
    (hr : p.RegularBand a b R) (hC : 0 < C)
    (hm : ∀ z ∈ halfBand a b R, ‖p.multiplier σ z‖ ≤ C * window T (ν-2) (p.chart z)) :
    TendstoUniformlyOn (fun i z => p.weighted σ (e.F i) (z+D) - p.weighted σ (e.F i) z)
      0 atTop {z | z ∈ halfBand a b R ∧ z+D ∈ halfBand a b R} := by
  have hx : AnalyticOnNhd ℂ X disk :=
    fun z hz => h.inside.analytic z (ball_subset_away _ hz)
  have hy : AnalyticOnNhd ℂ (image L X) disk :=
    fun z hz => (analyticAt_const.mul (hx z hz)).cexp
  obtain ⟨M,hM,hb⟩ := image_inv_deriv_bound h.inside hL
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  let η := ε/2 / (C*2*M+C)
  have hη : 0 < η := by unfold η; positivity
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp e.gap η hη,
    Metric.tendstoUniformlyOn_iff.mp (e.overlap_small h) η hη] with i hgap hrem
  intro z hz
  rw [Pi.zero_apply,dist_zero_left]
  have hal := hr.aligned hx hy hz.1 hz.2
  have hw := hal.1
  have hh := hm z hz.1
  have hw' : window T (ν-2) (p.chart z) ≤ 2 :=
    (window_le_depth _ _ hw).trans (mul_le_of_le_one_right (by norm_num)
      (Real.rpow_le_one (depth_pos hw).le (depth_le_one _) (by linarith [e.exponent])))
  have h₁ : ‖p.weighted σ (e.G i) z - p.weighted σ (e.F i) z‖ ≤ C * η := by
    have h₁' := hgap _ hw
    rw [Pi.zero_apply,dist_zero_left,Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (window_pos _ _ hw).le (norm_nonneg _))] at h₁'
    rw [weighted,weighted,← mul_sub,norm_mul,norm_sub_rev]
    refine (mul_le_mul_of_nonneg_right hh (norm_nonneg _)).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left h₁'.le hC.le
  have h₂ : ‖p.weighted σ (e.F i) (z+D) - p.weighted σ (e.G i) z‖ ≤
      C * 2 * (η * M) := by
    have h₂' := hrem _ hal.overlap
    rw [Pi.zero_apply,dist_zero_left] at h₂'
    rw [Escape.F,Escape.G,p.scaled_jump hs hσ hal,norm_mul,norm_neg,div_eq_mul_inv,norm_mul]
    exact mul_le_mul (hh.trans (mul_le_mul_of_nonneg_left hw' hC.le))
      (mul_le_mul h₂'.le (hb _ hw) (norm_nonneg _) hη.le) (by positivity) (by positivity)
  have h₃ : C*2*(η*M) + C*η = ε/2 := by
    rw [show C*2*(η*M) + C*η = η * (C*2*M+C) by ring]
    exact div_mul_cancel₀ _ (by positivity)
  exact ((norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    (add_le_add h₂ h₁)).trans_lt (h₃.trans_lt (half_lt_self hε))

end EndParam
end TetrationEnergy.Single.Rate

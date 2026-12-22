import TetrationEnergy.Single.Fixed.Branch.FixedGSeries
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-! The branch used for continuation is a difference of two log-sincs.
Its arguments avoid zero and its values are in the analytic log chart. -/

set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Fixed.Gluing
open Complex

def sinc (w : ℂ) := sin w / w
def H (w : ℂ) := log (sinc w)

variable {w : ℂ}

theorem sinc_bound (hw : w ≠ 0) (h : ‖w‖ ≤ 2.1) :
    ‖sinc w - 1‖ ≤ 0.21*‖w‖^2 := by
  rw [sinc,div_sub_one hw,norm_div,div_le_iff₀ (norm_pos_iff.mpr hw)]
  exact (sin_linear_error h).trans_eq (by ring)

theorem sinc_slit (hw : w ≠ 0) (h : ‖w‖ ≤ 2.1) : sinc w ∈ slitPlane := by
  have he : ‖sinc w-1‖ < 1 := by
    linarith only [sinc_bound hw h,pow_le_pow_left₀ (norm_nonneg w) h 2]
  simpa only [add_sub_cancel] using mem_slitPlane_of_norm_lt_one he

theorem sine_ne (hw : w ≠ 0) (h : ‖w‖ ≤ 2.1) : sin w ≠ 0 := by
  exact (div_ne_zero_iff.mp (slitPlane_ne_zero (sinc_slit hw h))).1

theorem H_analytic (hw : w ≠ 0) (h : ‖w‖ ≤ 2.1) : AnalyticAt ℂ H w :=
  (Complex.analyticAt_sin.div analyticAt_id hw).clog (sinc_slit hw h)

theorem H_deriv (hw : w ≠ 0) (h : ‖w‖ ≤ 2.1) :
    HasDerivAt H ((w*cos w - sin w) / w^2 / sinc w) w := by
  have hd := ((Complex.hasDerivAt_sin w).fun_div (hasDerivAt_id' w) hw).clog (sinc_slit hw h)
  refine hd.congr_deriv ?_
  rw [mul_one,mul_comm (cos w)]
  rfl

theorem H_deriv_eq (hw : w ≠ 0) (h : ‖w‖ ≤ 2.1) :
    deriv H w = cos w / sin w - 1/w := by
  rw [(H_deriv hw h).deriv,sinc]
  field_simp [sine_ne hw h]

theorem H_deriv_bound (hw : w ≠ 0) (h : ‖w‖ ≤ 1.42) : ‖deriv H w‖ ≤ 0.75*‖w‖ := by
  have hx : ‖w‖ ≤ 2.1 := h.trans (by norm_num)
  have hs : 0.574 ≤ ‖sinc w‖ := by
    have hl := norm_le_norm_sub_add (1:ℂ) (sinc w)
    rw [norm_one,norm_sub_rev] at hl
    linarith only [hl,sinc_bound hw hx,pow_le_pow_left₀ (norm_nonneg w) h 2]
  have hp := norm_pos_iff.mpr hw
  rw [(H_deriv hw hx).deriv,norm_div,norm_div,norm_pow,div_le_iff₀
    (lt_of_lt_of_le (by norm_num) hs), div_le_iff₀ (by positivity)]
  refine (sine_numerator h).trans ?_
  linarith only [mul_le_mul_of_nonneg_left hs (pow_pos hp 3).le,pow_pos hp 3]

theorem H_small (hw : w ≠ 0) (h : ‖w‖ ≤ 0.08) : ‖H w‖ ≤ 0.03*‖w‖ := by
  have he := sinc_bound hw (h.trans (by norm_num))
  have hs : ‖sinc w - 1‖ ≤ 1/2 := by
    linarith only [he,pow_le_pow_left₀ (norm_nonneg w) h 2]
  have hk := Complex.norm_log_one_add_half_le_self hs
  rw [add_sub_cancel] at hk
  refine hk.trans ?_
  linarith only [he,mul_le_mul_of_nonneg_right h (norm_nonneg w), norm_nonneg w]

theorem H_real {x : ℝ} (hx : 0 < x) (hu : x < Real.pi) : H x = (F x : ℂ) := by
  rw [H,sinc,F,Real.sinc_of_ne_zero hx.ne',← Complex.ofReal_sin,← Complex.ofReal_div,
    Complex.ofReal_log (div_pos (Real.sin_pos_of_pos_of_lt_pi hx hu) hx).le]

theorem H_endpoint {L : ℝ} (h : Certificate L) : H (θ L) = -(ℓ L : ℂ) := by
  rw [H_real h.root.angle.1 h.root.angle.2,h.F_endpoint,Complex.ofReal_neg]

theorem H_near {L : ℝ} (h : Certificate L) (hw : ‖w - (θ L : ℂ)‖ ≤ 0.08) :
    ‖H w - H (θ L)‖ ≤ 1.1*‖w - (θ L : ℂ)‖ := by
  have hm : ∀ z ∈ Metric.closedBall (θ L : ℂ) 0.08, z ≠ (0:ℂ) ∧ ‖z‖ ≤ 1.42 := by
    intro z hz
    rw [Metric.mem_closedBall,dist_eq_norm] at hz
    have hθ : ‖(θ L : ℂ)‖ = θ L := by
      rw [Complex.norm_real,Real.norm_of_nonneg h.root.angle.1.le]
    constructor
    · intro he
      rw [he,zero_sub,norm_neg,hθ] at hz
      linarith only [hz,h.theta.1]
    · linarith only [hθ,h.theta.2,hz,norm_le_norm_sub_add z (θ L : ℂ)]
  refine (convex_closedBall (θ L : ℂ) 0.08).norm_image_sub_le_of_norm_deriv_le
    (fun z hz => (H_deriv (hm _ hz).1 ((hm _ hz).2.trans (by norm_num))).differentiableAt)
    (fun z hz => (H_deriv_bound (hm _ hz).1 (hm _ hz).2).trans ?_)
    (Metric.mem_closedBall_self (by norm_num)) ?_
  · linarith only [(hm z hz).2]
  · rwa [Metric.mem_closedBall,dist_eq_norm]

end TetrationEnergy.Single.Fixed.Gluing

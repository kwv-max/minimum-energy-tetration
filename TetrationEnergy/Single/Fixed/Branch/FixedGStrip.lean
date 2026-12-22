import TetrationEnergy.Single.Fixed.Branch.FixedGSine

/-! Uniform horizontal distortion and differential bounds on the full
strip, including its two boundary lines. -/

set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Fixed
open Complex Gluing

theorem XY_im {z : ℂ} (hc : Chart z) (L : ℝ) : (Yc L z).im = -(X L z).im := by
  have hh := congrArg Complex.im (XY_sum hc L)
  rw [add_im,ofReal_im] at hh
  exact eq_neg_of_add_eq_zero_left (by rwa [add_comm])

namespace Certificate
variable {z : ℂ} {L : ℝ}

theorem X_re (h : Certificate L) (hs : |z.im| ≤ 2.43) : |(X L z).re| ≤ 1.73 := by
  rw [X,mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero,abs_mul,abs_of_pos h.root.angle.1]
  exact (mul_le_mul h.theta.2.le (Pq_real hs) (abs_nonneg _) (by norm_num)).trans
    (by norm_num)

theorem G_re_upper (h : Certificate L) (hs : |z.im| ≤ 2.43) :
    (G L z-z).re ≤ Real.log 2 := by
  have hc := strip_chart hs
  have hx := (sinc_norm_sq (h.X_ne hc) (h.X_norm hc) (h.X_re hs)).2
  have hy := (sinc_norm_sq (h.Yc_ne hc) (h.Yc_norm hc)
    (by rw [← X_neg]; exact h.X_re (by simpa))).1
  rw [XY_im hc,neg_sq] at hy
  have he : ‖sinc (X L z)‖ ≤ 2*‖sinc (Yc L z)‖ := by
    apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity)
    linarith only [hx,hy]
  have hp := norm_pos_iff.mpr (slitPlane_ne_zero (sinc_slit (h.X_ne hc) (h.X_norm hc)))
  have hq := norm_pos_iff.mpr (slitPlane_ne_zero (sinc_slit (h.Yc_ne hc) (h.Yc_norm hc)))
  have hh := Real.log_le_log hp he
  rw [Real.log_mul two_ne_zero hq.ne'] at hh
  rw [G,sub_re,sub_re,add_re,H,H,log_re,log_re]
  linarith only [hh]

theorem G_re_bound (h : Certificate L) (hs : |z.im| ≤ 2.43) :
    |(G L z-z).re| ≤ Real.log 2 := by
  have hh := h.G_re_upper (z := -z) (by simpa)
  rw [G_odd,← neg_sub',neg_re] at hh
  exact abs_le.mpr ⟨by linarith only [hh],h.G_re_upper hs⟩

theorem G_wide (h : Certificate L) (hs : |z.im| ≤ 2.43) :
    0.23 < (deriv (G L) z).re ∧ |(deriv (G L) z).im| < 1.8 ∧ |(G L z-z).re| < 0.7 :=
  ⟨(h.G_deriv_wide hs).1,(abs_im_le_norm _).trans_lt (h.G_deriv_wide hs).2,
    (h.G_re_bound hs).trans_lt (Box.logTwo.hi.trans_lt (by norm_num))⟩

end Certificate
end TetrationEnergy.Single.Fixed

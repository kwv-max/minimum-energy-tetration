import TetrationEnergy.Single.Fixed.Branch.FixedGStrip

/-! On the overlap with the horizontal strip the continued logarithm is
the principal one. The sign of the imaginary part of the sine ratio
determines the branch. -/

set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Fixed
open Complex Gluing

theorem Gluing.H_im {w : ℂ} (hw : w ≠ 0) (hn : ‖w‖ ≤ 2.1) :
    |(H w).im| < Real.pi/2 := by
  rw [H,log_im,abs_arg_lt_pi_div_two_iff]
  left
  have hr := (abs_le.mp ((abs_re_le_norm _).trans (sinc_bound hw hn))).1
  rw [sub_re,one_re] at hr
  linarith only [hr,pow_le_pow_left₀ (norm_nonneg w) hn 2]

namespace Certificate
variable {L : ℝ} {z : ℂ}

theorem exp_G_im_pos (h : Certificate L) (hs : |z.im| ≤ 2.43) (ht : 0 < z.im) :
    0 < (exp (G L z)).im := by
  have hc := strip_chart hs
  have ha : 0 < (X L z).im := by
    rw [X,mul_im,ofReal_re,ofReal_im,zero_mul,add_zero,Pq_im hc]
    exact mul_pos h.root.angle.1 (div_pos (mul_pos (Real.exp_pos _)
      (Real.sin_pos_of_pos_of_lt_pi ht (by linarith only [(abs_le.mp hs).2,Real.pi_gt_d2])))
      hc.N_pos)
  have hh := congrArg Complex.re (XY_sum hc L)
  rw [add_re,ofReal_re] at hh
  rw [h.exp_G hc,div_im,← sub_div]
  apply div_pos _ (normSq_pos.mpr (h.Yc_sine hc))
  rw [(sin_parts (X L z)).1,(sin_parts (X L z)).2,(sin_parts (Yc L z)).1,
    (sin_parts (Yc L z)).2,XY_im hc,Real.cosh_neg,Real.sinh_neg]
  convert mul_pos (mul_pos h.root.sine (Real.sinh_pos_iff.mpr ha)) (Real.cosh_pos (X L z).im) using 1
  rw [← hh,Real.sin_add]
  ring

theorem G_upper_half (h : Certificate L) (hs : |z.im| ≤ 2.43) (ht : 0 < z.im) :
    0 < (G L z).im ∧ (G L z).im < Real.pi := by
  have hc := strip_chart hs
  have he := h.exp_G_im_pos hs ht
  rw [exp_im] at he
  have hp := pos_of_mul_pos_right he (Real.exp_pos _).le
  have hx := abs_lt.mp (H_im (h.X_ne hc) (h.X_norm hc))
  have hy := abs_lt.mp (H_im (h.Yc_ne hc) (h.Yc_norm hc))
  have hg : -Real.pi < (G L z).im ∧ (G L z).im < 2*Real.pi := by
    rw [G,sub_im,add_im]
    constructor
    · linarith only [ht,hx.1,hy.2]
    · linarith only [(abs_le.mp hs).2,hx.2,hy.1,Real.pi_gt_d2]
  constructor
  · exact lt_of_not_ge fun hh => hp.not_ge
      (Real.sin_nonpos_of_nonpos_of_neg_pi_le hh hg.1.le)
  · by_contra! hh
    have hn := Real.sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr hh)
      (by linarith only [hg.2])
    rw [Real.sin_sub_pi] at hn
    exact hp.not_ge (neg_nonneg.mp hn)

theorem G_im_bound (h : Certificate L) (hs : |z.im| ≤ 2.43) :
    |(G L z).im| < Real.pi := by
  rcases lt_trichotomy 0 z.im with ht|ht|ht
  · have hh := h.G_upper_half hs ht
    rw [abs_of_pos hh.1]
    exact hh.2
  · have hh : z = (z.re : ℂ) := by apply Complex.ext <;> simp [← ht]
    rw [hh,h.G_real,ofReal_im,abs_zero]
    exact Real.pi_pos
  · have hh := h.G_upper_half (z := -z) (by simpa) (by rwa [neg_im,neg_pos])
    rw [G_odd,neg_im] at hh
    rw [abs_of_neg (neg_pos.mp hh.1)]
    exact hh.2

theorem G_principal (h : Certificate L) (hs : |z.im| ≤ 2.43) :
    G L z = log (sin (X L z) / sin (Yc L z)) := by
  have hg := abs_lt.mp (h.G_im_bound hs)
  rw [← h.exp_G (strip_chart hs),log_exp hg.1 hg.2.le]

end Certificate
end TetrationEnergy.Single.Fixed

import TetrationEnergy.Single.Fixed.Branch.FixedGMonotone

/-! The imaginary part of the continued seam is bounded between the
identity and its value on the imaginary axis in the lower half-strip. -/

set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Fixed
open Complex Gluing
open scoped ComplexConjugate

namespace Gluing
variable {z : ℂ}

theorem H_even (z : ℂ) : H (-z) = H z := by rw [H,H,sinc,sinc,sin_neg,neg_div_neg_eq]

theorem H_conj (hn : z ≠ 0) (hz : ‖z‖ ≤ 2.1) : H (conj z) = conj (H z) := by
  have hp := (abs_lt.mp (H_im hn hz)).2
  rw [H,log_im] at hp
  have hs : (sinc z).arg ≠ Real.pi := by linarith only [Real.pi_pos,hp]
  rw [H,H,← log_conj _ hs,sinc,sinc,sin_conj,map_div₀]

theorem pq_order (hc : Chart z) (hr : 0 ≤ z.re) : (Qq z).re ≤ (Pq z).re := by
  have he := congrArg Complex.re (pq_sum hc.ne)
  rw [add_re,one_re] at he
  have hu : (Qq z).re ≤ 1/2 := by
    rw [Qq_re,div_le_iff₀ hc.N_pos,N_eq]
    have hn : 1 ≤ Real.exp z.re := Real.one_le_exp_iff.mpr hr
    linarith only [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) hn 2]
  linarith only [he,hu]

end Gluing

namespace Certificate
variable {z : ℂ} {L : ℝ}

theorem G_conj (h : Certificate L) (hc : Chart z) : G L (conj z) = conj (G L z) := by
  have hx : X L (conj z) = conj (X L z) := by
    rw [X,X,Pq,Pq,exp_conj,map_mul,map_div₀,map_add,map_one,conj_ofReal]
  have hy : Yc L (conj z) = conj (Yc L z) := by
    rw [Yc,Yc,Qq,Qq,exp_conj,map_mul,map_inv₀,map_add,map_one,conj_ofReal]
  rw [G,G,hx,hy,H_conj (h.X_ne hc) (h.X_norm hc),H_conj (h.Yc_ne hc) (h.Yc_norm hc),
    map_sub,map_add]

theorem G_log_deriv (h : Certificate L) (hc : Chart z) :
    deriv (G L) z = exp (H (θ L : ℂ) - (H (X L z) + H (Yc L z))) := by
  have hs : sinc (θ L : ℂ) ≠ 0 := by
    rw [sinc,← ofReal_sin]
    exact div_ne_zero (ofReal_ne_zero.mpr h.root.sine.ne') h.theta_ne
  rw [h.G_deriv_eq hc,H,H,H,exp_sub,exp_add,exp_log hs,
    exp_log (slitPlane_ne_zero (sinc_slit (h.X_ne hc) (h.X_norm hc))),
    exp_log (slitPlane_ne_zero (sinc_slit (h.Yc_ne hc) (h.Yc_norm hc))),
    sinc,sinc,sinc,← ofReal_sin]
  field_simp [h.theta_ne,h.X_ne hc,h.Yc_ne hc,h.X_sine hc,h.Yc_sine hc]
  unfold X Yc
  ring

theorem X_im_neg (h : Certificate L) (hc : Chart z)
    (hy : -Real.pi < z.im) (ht : z.im < 0) : (X L z).im < 0 := by
  rw [X,mul_im,ofReal_re,ofReal_im,zero_mul,add_zero,Pq_im hc]
  have hs := Real.sin_pos_of_pos_of_lt_pi (neg_pos.mpr ht) (by linarith only [hy])
  rw [Real.sin_neg] at hs
  exact mul_neg_of_pos_of_neg h.root.angle.1 (div_neg_of_neg_of_pos
    (mul_neg_of_pos_of_neg (Real.exp_pos _) (neg_pos.mp hs)) hc.N_pos)

theorem G_im_lower (h : Certificate L) (hc : Chart z)
    (hy : -Real.pi < z.im) (ht : z.im < 0) : z.im ≤ (G L z).im := by
  have hr := congrArg Complex.re (XY_sum hc L)
  rw [add_re,ofReal_re] at hr
  have hh := H_im_mono (z := -Yc L z) (w := X L z) (by rw [neg_im,XY_im hc,neg_neg])
    (h.X_im_neg hc hy ht) (by rw [neg_re]; linarith only [hr,h.root.angle.1])
    (by rw [norm_neg];exact h.Yc_norm hc) (h.X_norm hc)
  rw [H_even] at hh
  rw [G,sub_im,add_im]
  linarith only [hh]

theorem G_deriv_im_nonpos (h : Certificate L) (hc : Chart z)
    (hy : -Real.pi < z.im) (ht : z.im < 0) (hr : 0 ≤ z.re) :
    (deriv (G L) z).im ≤ 0 := by
  have ho : (Yc L z).re ≤ (X L z).re := by
    simp only [X,Yc,mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero]
    exact mul_le_mul_of_nonneg_left (pq_order hc hr) h.root.angle.1.le
  have hh := H_im_mono (z := conj (Yc L z)) (w := X L z)
    (by rw [conj_im,XY_im hc,neg_neg]) (h.X_im_neg hc hy ht) (by rwa [conj_re])
    (by rw [norm_conj];exact h.Yc_norm hc) (h.X_norm hc)
  rw [H_conj (h.Yc_ne hc) (h.Yc_norm hc),conj_im] at hh
  have hx := abs_lt.mp (H_im (h.X_ne hc) (h.X_norm hc))
  have hy' := abs_lt.mp (H_im (h.Yc_ne hc) (h.Yc_norm hc))
  rw [h.G_log_deriv hc,exp_im,H_endpoint h,sub_im,neg_im,ofReal_im,add_im]
  exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
    (Real.sin_nonpos_of_nonpos_of_neg_pi_le (by linarith only [hh])
      (by linarith only [hx.2,hy'.2]))

end Certificate
end TetrationEnergy.Single.Fixed

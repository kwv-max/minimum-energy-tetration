import TetrationEnergy.Single.Fixed.Branch.FixedGSeam
import TetrationEnergy.Single.Fixed.Branch.FixedGImage
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! Imaginary distortion of the continued seam logarithm.
For arguments in the right half plane, the sign of the imaginary part
of log(sinc) is enough. Only the other argument needs a norm bound. -/

set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Orbit
open Complex Set Fixed Fixed.Gluing
open scoped Real ComplexConjugate

variable {z w : ℂ} {L : ℝ}

private theorem sinh_le (y : ℝ) (hy : 0 ≤ y) : Real.sinh y ≤ y * Real.cosh y := by
  let f (t : ℝ) := t * Real.cosh t - Real.sinh t
  have hd (t : ℝ) : HasDerivAt f (t * Real.sinh t) t := by
    exact (((hasDerivAt_id' t).mul (Real.hasDerivAt_cosh t)).sub (Real.hasDerivAt_sinh t)).congr_deriv (by ring)
  have hm : MonotoneOn f (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _)
      (fun t _ => (hd t).continuousAt.continuousWithinAt)
      (fun t _ => (hd t).differentiableAt.differentiableWithinAt)
    intro t ht
    have ht' : 0 ≤ t := interior_subset ht
    rw [(hd t).deriv]
    exact mul_nonneg ht' (Real.sinh_nonneg_iff.mpr ht')
  have he := hm self_mem_Ici hy hy
  simpa [f,sub_nonneg] using he

private theorem cos_mul_le_sin {x : ℝ} (hx : 0 ≤ x) (hπ : x ≤ π) :
    x * Real.cos x ≤ Real.sin x := by
  let f (t : ℝ) := Real.sin t - t * Real.cos t
  have hd (t : ℝ) : HasDerivAt f (t * Real.sin t) t := by
    exact ((Real.hasDerivAt_sin t).sub ((hasDerivAt_id' t).mul (Real.hasDerivAt_cos t))).congr_deriv (by ring)
  have hm : MonotoneOn f (Icc 0 π) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun t _ => (hd t).continuousAt.continuousWithinAt)
      (fun t _ => (hd t).differentiableAt.differentiableWithinAt)
    intro t ht
    have ht' : t ∈ Icc 0 π := interior_subset ht
    rw [(hd t).deriv]
    exact mul_nonneg ht'.1 (Real.sin_nonneg_of_nonneg_of_le_pi ht'.1 ht'.2)
  have he := hm (left_mem_Icc.mpr Real.pi_pos.le) ⟨hx,hπ⟩ hx
  simpa [f,sub_nonneg] using he

theorem log_sinc_lower (hx : w.re ∈ Icc 0 π) (hy : w.im ≤ 0) : 0 ≤ (H w).im := by
  rw [H,log_im,arg_nonneg_iff,sinc,div_im,← sub_div,(sin_parts w).1,(sin_parts w).2]
  apply div_nonneg _ (normSq_nonneg _)
  have hs := Real.sin_nonneg_of_nonneg_of_le_pi hx.1 hx.2
  have ha := mul_le_mul_of_nonneg_right (cos_mul_le_sin hx.1 hx.2)
    (Real.sinh_nonneg_iff.mpr (neg_nonneg.mpr hy))
  have hb := mul_le_mul_of_nonneg_left (sinh_le (-w.im) (neg_nonneg.mpr hy)) hs
  rw [Real.sinh_neg] at ha hb
  rw [Real.cosh_neg] at hb
  linarith only [ha,hb]

theorem log_sinc_conj (hw : w ≠ 0) (hn : ‖w‖ ≤ 2.1) :
    H (conj w) = conj (H w) := by
  have he : sinc (conj w) = conj (sinc w) := by
    rw [sinc,sinc,sin_conj,map_div₀]
  rw [H,H,he,log_conj _ (slitPlane_arg_ne_pi (sinc_slit hw hn))]

theorem log_sinc_upper (hw : w ≠ 0) (hn : ‖w‖ ≤ 2.1)
    (hx : w.re ∈ Icc 0 π) (hy : 0 ≤ w.im) : (H w).im ≤ 0 := by
  have h := log_sinc_lower (w := conj w) hx (by rwa [conj_im,neg_nonpos])
  rwa [log_sinc_conj hw hn,conj_im,neg_nonneg] at h

/-- The distance from 1 to the ray of w bounds the sine of its angle. -/
theorem sin_abs_arg (w : ℂ) : Real.sin |arg w| ≤ ‖w-1‖ := by
  have hs : Real.sin (arg w)^2 ≤ ‖w-1‖^2 := by
    rw [sub_one_sq,← norm_mul_cos_arg w]
    linarith only [sq_nonneg (‖w‖ - Real.cos (arg w)),Real.sin_sq_add_cos_sq (arg w)]
  apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (norm_nonneg _)
  rcases le_total 0 (arg w) with hp|hn
  · rwa [abs_of_nonneg hp]
  · rwa [abs_of_nonpos hn,Real.sin_neg,neg_sq]

private theorem small_arg (hw : w ≠ 0) (hn : ‖w‖ ≤ 2.1) (hb : ‖sinc w - 1‖ ≤ 0.55) :
    0.94 * |(H w).im| ≤ ‖sinc w - 1‖ := by
  have h := H_im hw hn
  rw [H,log_im] at h ⊢
  have hs := sin_abs_arg (sinc w)
  have h₀ : |arg (sinc w)| ≤ 0.6 := by
    by_contra! ha
    have he := Real.sin_le_sin_of_le_of_le_pi_div_two
      (by linarith [Real.pi_pos] : -(π/2) ≤ (0.6:ℝ)) h.le ha.le
    linarith only [he,hs,hb,Real.sin_ge_sub_cube (by norm_num : (0:ℝ) ≤ 0.6)]
  have hp := abs_nonneg (arg (sinc w))
  have h₁ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp h₀ 2) hp
  linarith only [hs,h₁,Real.sin_ge_sub_cube hp]

theorem opposite_arg (h : Certificate L) (hw : w ≠ 0) (hn : ‖w‖ ≤ θ L * 1.2) :
    |(H w).im| < θ L - 0.69 := by
  have hc : ‖w‖ ≤ 2.1 := by linarith only [hn,h.theta.2]
  have h₁ := sinc_bound hw hc
  have h₂ := pow_le_pow_left₀ (norm_nonneg w) hn 2
  have h₃ := mul_nonneg (sub_nonneg.mpr h.theta.1.le) (sub_nonneg.mpr h.theta.2.le)
  have h₄ : ‖sinc w-1‖ ≤ 0.55 := by linarith only [h₁,h₂,h₃,h.theta.2]
  linarith only [small_arg hw hc h₄,h₁,h₂,h₃,h.theta.1]

/-- The sinc argument in the left half plane is always the smaller one. -/
theorem q_bound_left (hs : |z.im| ≤ 2.43) (hr : (Qq z).re ≤ 0) : ‖Qq z‖ ≤ 1.2 := by
  have hp := (strip_chart hs).N_pos
  rw [Qq_re,div_le_iff₀ hp,zero_mul] at hr
  have hc := mul_le_mul_of_nonneg_left (cosine_lower hs) (Real.exp_pos z.re).le
  apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by norm_num)
  rw [Qq,norm_inv,inv_pow,Complex.sq_norm,← one_div]
  change 1 / N z ≤ 1.2^2
  rw [div_le_iff₀ hp,N_eq]
  linarith only [hc,hr,sq_nonneg (Real.exp z.re - 1.30)]

theorem log_increment (h : Certificate L) (hs : |z.im| ≤ 2.43) (hi : z.im ≤ 0) :
    z.im - (θ L - 0.69) < (G L z).im := by
  have hc := strip_chart hs
  have hx : (X L z).im ≤ 0 := by
    rw [X,mul_im,ofReal_im,ofReal_re,zero_mul,add_zero,Pq_im hc]
    exact mul_nonpos_of_nonneg_of_nonpos h.root.angle.1.le
      (div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
        (Real.sin_nonpos_of_nonpos_of_neg_pi_le hi
          (by linarith only [(abs_le.mp hs).1,Real.pi_gt_d2]))) hc.N_pos.le)
  have hy : 0 ≤ (Yc L z).im := by rw [XY_im hc]; exact neg_nonneg.mpr hx
  have hxr : (X L z).re ≤ π := by linarith only [(abs_le.mp (h.X_re hs)).2,Real.pi_gt_d2]
  have hyr : (Yc L z).re ≤ π := by
    have hh := h.X_re (z := -z) (by simpa)
    rw [X_neg] at hh
    linarith only [(abs_le.mp hh).2,Real.pi_gt_d2]
  have hxy := congrArg Complex.re (XY_sum hc L)
  rw [add_re,ofReal_re] at hxy
  rw [G,sub_im,add_im]
  rcases le_total 0 (X L z).re with hp|hp
  · have h₁ := log_sinc_lower ⟨hp,hxr⟩ hx
    rcases le_total 0 (Yc L z).re with hq|hq
    · have h₂ := log_sinc_upper (h.Yc_ne hc) (h.Yc_norm hc) ⟨hq,hyr⟩ hy
      linarith only [h₁,h₂,h.theta.1]
    · have hq' : (Qq z).re ≤ 0 := by
        rw [Yc,mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero] at hq
        exact nonpos_of_mul_nonpos_right hq h.root.angle.1
      have hb : ‖Yc L z‖ ≤ θ L * 1.2 := by
        rw [Yc,norm_mul,h.theta_norm]
        exact mul_le_mul_of_nonneg_left (q_bound_left hs hq') h.root.angle.1.le
      linarith only [h₁,(abs_lt.mp (opposite_arg h (h.Yc_ne hc) hb)).2]
  · have hq : 0 ≤ (Yc L z).re := by linarith only [hxy,hp,h.theta.1]
    have h₂ := log_sinc_upper (h.Yc_ne hc) (h.Yc_norm hc) ⟨hq,hyr⟩ hy
    have hp' : (Qq (-z)).re ≤ 0 := by
      rw [X,mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero] at hp
      rw [Qq_neg]
      exact nonpos_of_mul_nonpos_right hp h.root.angle.1
    have hb : ‖X L z‖ ≤ θ L * 1.2 := by
      rw [X,norm_mul,h.theta_norm,← Qq_neg]
      exact mul_le_mul_of_nonneg_left (q_bound_left (by simpa) hp') h.root.angle.1.le
    linarith only [h₂,(abs_lt.mp (opposite_arg h (h.X_ne hc) hb)).1]

end TetrationEnergy.Single.Orbit

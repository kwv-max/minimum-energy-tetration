import TetrationEnergy.Single.Contour.ContourRay
import TetrationEnergy.Single.Contour.ContourParameters

/-!
# Exact pole distances in the reciprocal chart

For v = −x + i(π + y), compute the norm of z = 1/w and compare
κ² to the two distances from U(z) to the ends of [0,z].
-/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Contour
open Set Real
open Complex (I)
variable {T d m Y κ x y t : ℝ} {U : ℂ → ℂ}

/-- The coordinate u = exp(v − i b) on the path through infinity. -/
def poleU (T x y : ℝ) := Complex.exp (-(x:ℂ) + ((y-T:ℝ):ℂ)*I)
def poleZ (T x y : ℝ) := recip T (poleU T x y)
def poleValue (m Y t : ℝ) : ℂ := (m:ℂ) + ((Y * (cosh (t/2)/sinh (t/2)) : ℝ):ℂ)*I

theorem poleU_zero (T : ℝ) : poleU T 0 0 = circleMap 0 1 (-T) := by
  simp [poleU,circleMap_zero]

theorem poleU_norm (T x y : ℝ) : ‖poleU T x y‖ = exp (-x) := by
  simp [poleU,Complex.norm_exp]

theorem poleU_im (T x y : ℝ) : (poleU T x y).im = exp (-x) * sin (y-T) := by
  simp [poleU,Complex.exp_im]

theorem poleU_lower (h : PoleParameters T d m Y) (x : ℝ) (hy : |y| ≤ 0.625) :
    (poleU T x y).im < 0 := by
  rw [poleU_im, ← neg_sub T y,sin_neg]
  exact mul_neg_of_pos_of_neg (exp_pos _) (neg_neg_of_pos
    (sin_pos_of_pos_of_lt_pi (by linarith only [(abs_le.mp hy).2,h.angle.1])
      (by linarith only [(abs_le.mp hy).1,h.angle.2])))

private theorem poleU_num (T x y : ℝ) :
    ‖1 - circleMap 0 1 T * poleU T x y‖^2 =
      4*exp (-x)*(sinh (x/2)^2 + sin (y/2)^2) := by
  have hm : circleMap 0 1 T * poleU T x y =
      Complex.exp (-(x:ℂ) + (y:ℂ)*I) := by
    rw [poleU,circleMap_zero,Complex.ofReal_one,one_mul,← Complex.exp_add]
    push_cast
    congr 1
    ring
  have hc : 2 * sinh (x/2)^2 = cosh x - 1 := by
    have h₂ := cosh_two_mul (x/2)
    rw [mul_div_cancel₀ _ two_ne_zero] at h₂
    linarith only [h₂,cosh_sq_sub_sinh_sq (x/2)]
  have hs : 2 * sin (y/2)^2 = 1-cos y := by
    have h₂ := cos_two_mul_eq_one_sub (y/2)
    rw [mul_div_cancel₀ _ two_ne_zero] at h₂
    linarith only [h₂]
  have he : exp (-x) * exp x = 1 := by rw [← exp_add, neg_add_cancel,exp_zero]
  rw [cosh_eq] at hc
  rw [hm, ← Complex.normSq_eq_norm_sq,Complex.normSq_sub,Complex.normSq_one,one_mul,
    Complex.conj_re,Complex.normSq_eq_norm_sq,Complex.norm_exp,Complex.exp_re]
  simp only [Complex.add_re,Complex.neg_re,Complex.ofReal_re,Complex.mul_I_re,Complex.ofReal_im,
    neg_zero,add_zero,Complex.add_im,Complex.neg_im,Complex.mul_I_im,zero_add]
  linarith only [he,congrArg (fun u : ℝ => exp (-x) * u) hc,
    congrArg (fun u : ℝ => exp (-x) * u) hs]

theorem poleZ_identity (h : PoleParameters T d m Y) (hx : 0 < x) (hy : |y| ≤ 0.625) :
    (1/sin T^2 + poleRatio T x y) * sin T^2 * ‖poleZ T x y‖^2 = 1 := by
  have hu := poleU_lower h x hy
  have hd := recip_den h.angle' hu.le
  have hq := recip_gap h.angle' hu.le
  rw [poleU_im,sin_sub] at hq
  have hn : ‖poleZ T x y‖^2 * ‖circleMap 0 1 T - poleU T x y‖^2 =
      4*exp (-x)*(sinh (x/2)^2 + sin (y/2)^2) := by
    rw [poleZ,recip,norm_div,div_pow,div_mul_cancel₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hd))]
    exact poleU_num T x y
  have hs := sin_pos_of_pos_of_lt_pi h.angle'.1 h.angle'.2
  have hp := sinh_pos_iff.mpr (half_pos hx)
  have hm : ‖circleMap 0 1 T - poleU T x y‖^2 =
      (1/sin T^2 + poleRatio T x y) * sin T^2 *
        (4*exp (-x)*(sinh (x/2)^2 + sin (y/2)^2)) := by
    change (1 - ‖poleZ T x y‖^2) * _ = _ at hq
    have he : ‖circleMap 0 1 T - poleU T x y‖^2 =
        4*exp (-x)*(sinh (x/2)^2 + sin (y/2)^2) -
          4*sin T*(exp (-x)*(sin y*cos T - cos y*sin T)) := by
      linarith only [hq,hn]
    rw [he,poleRatio]
    have hp' : 0 < sinh (x/2)^2 + sin (y/2)^2 := by positivity
    field_simp
    ring
  apply mul_right_cancel₀ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hd))
  rw [mul_assoc,hn,one_mul,hm]

theorem poleZ_scale (h : PoleParameters T d m Y) (hx : 0 < x) (hy : |y| ≤ 0.625)
    (hκ : κ = Y*d/sin T) :
    (Y^2*‖poleZ T x y‖^2) * (d^2 * (1/sin T^2 + poleRatio T x y)) = κ^2 := by
  have hs := sin_pos_of_pos_of_lt_pi h.angle'.1 h.angle'.2
  rw [hκ,div_pow,eq_div_iff (pow_ne_zero 2 hs.ne')]
  linear_combination Y^2*d^2 * poleZ_identity h hx hy

theorem farthest_pole {z : ℂ} (h : PoleParameters T d m Y) (hz : U z = z * poleValue m Y t) :
    farthest U z ^ 2 ≤
      Y^2*‖z‖^2 * ((max m (1-m))^2/Y^2 + (cosh (t/2)/sinh (t/2))^2) := by
  have hY := h.Y_pos
  have he : U z-z = z*(poleValue m Y t-1) := by rw [hz]; ring
  have h₁ := pow_le_pow_left₀ h.m_range.1 (le_max_left m (1-m)) 2
  have h₂ := pow_le_pow_left₀ (sub_nonneg.mpr h.m_range.2) (le_max_right m (1-m)) 2
  rw [farthest,he,hz,norm_mul,norm_mul]
  rcases le_total (‖z‖ * ‖poleValue m Y t‖) (‖z‖ * ‖poleValue m Y t - 1‖) with ha|ha
  · rw [max_eq_right ha,mul_pow,← Complex.normSq_eq_norm_sq (poleValue m Y t-1),
      Complex.normSq_apply]
    simp only [poleValue,Complex.sub_re,Complex.add_re,Complex.ofReal_re,Complex.mul_I_re,
      Complex.ofReal_im,neg_zero,add_zero,Complex.one_re,Complex.sub_im,Complex.add_im,
      Complex.mul_I_im,zero_add,Complex.one_im,sub_zero]
    field_simp
    linarith only [mul_le_mul_of_nonneg_left h₂ (sq_nonneg ‖z‖)]
  · rw [max_eq_left ha,mul_pow,← Complex.normSq_eq_norm_sq (poleValue m Y t),
      Complex.normSq_apply]
    simp only [poleValue,Complex.add_re,Complex.ofReal_re,Complex.mul_I_re,Complex.ofReal_im,
        neg_zero,add_zero,Complex.add_im,Complex.mul_I_im,zero_add]
    field_simp
    linarith only [mul_le_mul_of_nonneg_left h₁ (sq_nonneg ‖z‖)]

/-- The pole admits the uniform quadratic gap 0.02 Y² |z|² in the reciprocal disk. -/
theorem pole_margin (h : PoleParameters T d m Y) (hκ : κ = Y*d/sin T)
    (ht : t ∈ Ioc 0 5) (hx : x ∈ Ioc 0 (upperX d t)) (hy : |y| ≤ 0.025*t^2)
    (hz : U (poleZ T x y) = poleZ T x y * poleValue m Y t) :
    farthest U (poleZ T x y) ^ 2 + 0.02*Y^2*‖poleZ T x y‖^2 ≤ κ^2 := by
  have hy' : |y| ≤ 0.625 := by linarith only [hy,pow_le_pow_left₀ ht.1.le ht.2 2]
  have h₁ := poleZ_scale h hx.1 hy' hκ
  have h₂ := farthest_pole h hz
  have h₃ := h.clear.trans (clearance_le h.lower h.cot ht hx hy)
  linarith only [h₁,h₂,mul_le_mul_of_nonneg_left h₃ (show 0 ≤ Y^2*‖poleZ T x y‖^2 by positivity)]

end TetrationEnergy.Single.Contour

import TetrationEnergy.Single.Fixed.Branch.FixedGDerivative
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-! Control the ratio of the two sinc factors by exploiting that their
imaginary parts are opposite. -/

set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Fixed.Gluing
open Complex

theorem sin_parts (z : ℂ) :
    (sin z).re = Real.sin z.re * Real.cosh z.im ∧
    (sin z).im = Real.cos z.re * Real.sinh z.im := by
  have he : sin z = (Real.sin z.re : ℂ) * (Real.cosh z.im : ℂ) +
      (Real.cos z.re : ℂ) * ((Real.sinh z.im : ℂ) * I) := by
    rw [ofReal_sin,ofReal_cosh,ofReal_cos,ofReal_sinh,← cos_mul_I,← sin_mul_I,
      ← sin_add,re_add_im]
  rw [he]
  simp only [add_re,add_im,mul_re,mul_im,ofReal_re,ofReal_im,I_re,I_im,zero_mul,mul_zero,
    zero_add,add_zero,sub_zero,mul_one,and_self]

theorem sin_norm_sq (z : ℂ) :
    ‖sin z‖^2 = Real.sin z.re ^ 2 + Real.sinh z.im ^ 2 := by
  rw [Complex.sq_norm,normSq_apply,(sin_parts z).1,(sin_parts z).2]
  linear_combination (Real.sin z.re)^2 * (Real.cosh_sq_sub_sinh_sq z.im) +
    (Real.sinh z.im)^2 * (Real.sin_sq_add_cos_sq z.re)

private theorem real_sin_lower {x : ℝ} (hx : |x| ≤ 1.73) :
    0.25*x^2 ≤ Real.sin x ^ 2 := by
  have h : 0.5*|x| ≤ Real.sin |x| := by
    linarith only [Real.sin_ge_sub_cube (abs_nonneg x),abs_nonneg x,
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hx 2) (abs_nonneg x)]
  have hh := pow_le_pow_left₀ (by positivity) h 2
  rw [mul_pow,sq_abs] at hh
  rcases le_total 0 x with hp|hn
  · rw [abs_of_nonneg hp] at hh
    linarith only [hh]
  · rw [abs_of_nonpos hn,Real.sin_neg,neg_sq] at hh
    linarith only [hh]

private theorem real_sinh_upper {y : ℝ} (hy : |y| ≤ 2.1) :
    Real.sinh y ^ 2 ≤ y^2 + 0.65*y^4 := by
  have he := sin_linear_error (z := (y : ℂ)*I) (by simpa using hy)
  rw [sin_mul_I,← ofReal_sinh,← sub_mul,norm_mul,norm_I,mul_one,← ofReal_sub,
    norm_real,Real.norm_eq_abs,norm_mul,norm_real,Real.norm_eq_abs,norm_I,mul_one] at he
  have hs : |Real.sinh y| ≤ |y|+0.21*|y|^3 := by
    have hn := norm_le_norm_sub_add (Real.sinh y) y
    simp only [Real.norm_eq_abs] at hn
    linarith only [hn,he]
  have hh := pow_le_pow_left₀ (abs_nonneg _) hs 2
  rw [sq_abs] at hh
  rw [← sq_abs y,← Even.pow_abs (by decide : Even 4) y]
  linarith only [hh,pow_nonneg (abs_nonneg y) 4,
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hy 2)
      (pow_nonneg (abs_nonneg y) 4)]

theorem sinc_norm_sq {z : ℂ} (hne : z ≠ 0) (hn : ‖z‖ ≤ 2.1) (hr : |z.re| ≤ 1.73) :
    0.25*(1+0.65*z.im^2) ≤ ‖sinc z‖^2 ∧ ‖sinc z‖^2 ≤ 1+0.65*z.im^2 := by
  have hp := pow_pos (norm_pos_iff.mpr hne) 2
  have hs : z.im^2 ≤ Real.sinh z.im ^ 2 := by
    apply sq_le_sq.mpr
    rw [Real.abs_sinh]
    exact Real.self_le_sinh_iff.mpr (abs_nonneg _)
  have hq : ‖z‖^2 = z.re^2 + z.im^2 := by linarith only [sq_norm_sub_sq_re z]
  rw [sinc,norm_div,div_pow,sin_norm_sq,le_div_iff₀ hp,div_le_iff₀ hp]
  constructor
  · linarith only [hq,real_sin_lower hr,hs,sq_nonneg z.im,
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hn 2) (sq_nonneg z.im)]
  · rw [hq]
    linarith only [Real.sin_sq_le_sq (x := z.re),real_sinh_upper ((abs_im_le_norm _).trans hn),
      mul_nonneg (sq_nonneg z.im) (sq_nonneg z.re)]

end TetrationEnergy.Single.Fixed.Gluing

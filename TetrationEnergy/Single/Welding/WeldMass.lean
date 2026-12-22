import TetrationEnergy.Single.Welding.WeldStrips
import TetrationEnergy.Single.Welding.WeldSharp

/-! The real mass of the seam measure is fixed by the multiplier.
This gives a sharper global angle estimate than the absolute L¹ bound. -/
noncomputable section
namespace TetrationEnergy.Single.Weld
open Set Filter Topology Fixed Complex MeasureTheory
open scoped Real ComplexConjugate

variable {L : ℝ} {u : Cb}

def realWeight (L : ℝ) (u : Cb) (t : ℝ) := J L t * (exp (u t)).re

theorem total_integrable (h : Certificate L) (hu : mapsBox outer u) :
    Integrable (fun t => (J L t:ℂ) * exp (u t)) := by
  have hc := (continuous_ofReal.comp h.J_continuous).mul u.continuous.cexp
  refine (h.J_mass.1.abs.mul_const outer.M).mono' hc.aestronglyMeasurable ?_
  apply ae_of_all
  intro t
  rw [norm_mul,norm_real,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (hu.norm_exp_le _) (abs_nonneg _)

theorem realWeight_int (h : Certificate L) (hu : mapsBox outer u) : Integrable (realWeight L u) := by
  have hi : Integrable (fun t => ((J L t:ℂ)*exp (u t)).re) := (total_integrable h hu).re
  unfold realWeight
  simpa using hi

theorem realWeight_pos (h : Certificate L) (hu : mapsBox outer u) (t : ℝ) :
    0 < realWeight L u t :=
  mul_pos (h.J_pos _) (outer.pos.trans_le (hu.re_exp_ge _))

theorem integral_weight (h : Certificate L) (hu : mapsBox outer u) :
    (∫ t, realWeight L u t) = (total L u).re := by
  have hi : (∫ t, ((J L t:ℂ)*exp (u t)).re) = (total L u).re := integral_re (total_integrable h hu)
  simpa [realWeight] using hi

theorem scale_im (z : ℂ) : (scale 1 z).im = -z.re/(2*π) := by
  have hh : scale 1 z = (z*(-I)) * (((2*π)⁻¹:ℝ):ℂ) := by
    rw [scale,ofReal_inv,ofReal_mul,ofReal_ofNat,ofReal_one,one_mul,div_eq_mul_inv]
  rw [hh,mul_im,ofReal_re,ofReal_im]
  simp [div_eq_mul_inv]

theorem real_mass (h : Certificate L) (hu : Solves outer L (h₀ L) 1 u) :
    (∫ t, realWeight L u t) = 4*π * (β L).arg := by
  have ht : Tendsto (fun x : ℝ => H L (h₀ L) 1 u x 0) atBot
      (𝓝 (leftH L (h₀ L) 1 u)) :=
    H_left h hu.1 tendsto_id (Eventually.of_forall fun _ => by simp [Real.pi_pos.le])
  have hi := le_of_tendsto (continuous_im.continuousAt.tendsto.comp ht).abs
    (Eventually.of_forall fun t => (H_im h hu.1 abs_one t 0).trans (outer_bounds h).sides)
  change |(leftH L (h₀ L) 1 u).im| ≤ 0.132 at hi
  have he := (outer_slopes h hu).1
  unfold limitVector at he
  have hx := congrArg Complex.log he
  rw [Complex.log_exp (by rw [neg_im]; linarith [(abs_le.mp hi).2,Real.pi_gt_three])
    (by rw [neg_im]; linarith [(abs_le.mp hi).1,Real.pi_gt_three])] at hx
  have hm := congrArg Complex.im hx
  rw [neg_im,leftH,add_im,ofReal_im,zero_add,scale_im,Complex.div_ofNat_re,log_im] at hm
  rw [integral_weight h hu.1,← hm]
  field_simp
  ring

theorem lin_re (h : Certificate L) (hu : Solves outer L (h₀ L) 1 u) (x : ℝ) :
    |(lin L u x).re| ≤ 4*π * (β L).arg := by
  have hi : (∫ t, (linearTerm L u x t).re) = (lin L u x).re := integral_re (linear_int h hu.1 x)
  rw [← hi,← Real.norm_eq_abs,← real_mass h hu]
  refine norm_integral_le_of_norm_le (realWeight_int h hu.1) ?_
  apply ae_of_all
  intro t
  have hn := (realWeight_pos h hu.1 t).le
  unfold realWeight at hn
  unfold linearTerm flip realWeight
  split <;> simp only [Real.norm_eq_abs,neg_re,abs_neg,mul_re,ofReal_re,ofReal_im,zero_mul,
    sub_zero,abs_of_nonneg hn,le_refl]

theorem refined_angle (h : Certificate L) (hu : Solves outer L (h₀ L) 1 u)
    {a d : ℝ} (ha : 0 < a) (hd : ∀ t, |Jprime L t| ≤ d)
    (hm : ∀ x y r, a * |r| ≤ (jump u x y r).re) (x y : ℝ) :
    |(H L (h₀ L) 1 u x y).im| ≤ (β L).arg + π*d/(6*a) := by
  have ht : ‖logPart L u x y‖ ≤ d * (π^2/(3*a)) := by
    refine (norm_integral_le_of_norm_le ((major_int ha).const_mul d) ?_).trans ?_
    · filter_upwards [ae_diff 0] with r hr
      rw [logTerm,norm_mul,norm_real,Real.norm_eq_abs]
      exact mul_le_mul (hd _) (norm_K_le ha hr (hm _ _ _))
        (norm_nonneg _) ((abs_nonneg _).trans (hd 0))
    · rw [integral_const_mul,major_mass ha]
  rw [H,add_im,ofReal_im,zero_add,scale_im,abs_div,abs_neg,abs_of_pos (by positivity : 0 < 2*π),
    sub_re,Complex.div_ofNat_re]
  apply (div_le_div_of_nonneg_right (abs_sub _ _) (by positivity : 0 ≤ 2*π)).trans
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  refine (div_le_div_of_nonneg_right
    (add_le_add (div_le_div_of_nonneg_right (lin_re h hu x) (by norm_num : (0:ℝ) ≤ 2))
      ((abs_re_le_norm _).trans ht)) (by positivity : 0 ≤ 2*π)).trans_eq ?_
  field_simp
  ring

end TetrationEnergy.Single.Weld

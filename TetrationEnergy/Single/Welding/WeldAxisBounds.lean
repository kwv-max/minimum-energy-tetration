import TetrationEnergy.Single.Welding.WeldAxis

/-! The lower comparison uses integration by parts on compact intervals;
its boundary term is nonnegative. The upper comparison keeps a positive
tail allowance even at the middle of the strip. -/
noncomputable section
namespace TetrationEnergy.Single.Weld
open Set Complex Fixed MeasureTheory Filter Topology
open scoped Real ComplexConjugate

variable {L y A b : ℝ} {u : Cb}

def linAxis (L : ℝ) (u : Cb) (t : ℝ) := J L t * (exp (u t)).im

theorem linAxis_int (h : Certificate L) (hu : Solves outer L (h₀ L) 1 u) :
    IntegrableOn (linAxis L u) (Ioi (0:ℝ)) := by
  have hi : Integrable (fun t => (linearTerm L u 0 t).im) := (linear_int h hu.1 0).im
  refine hi.integrableOn.congr_fun ?_ measurableSet_Ioi
  intro t ht
  simp [linAxis,linearTerm,flip,if_pos (le_of_lt (show 0 < t from ht)),mul_im]

theorem linAxis_eq (h : Certificate L) (hu : Solves outer L (h₀ L) 1 u) :
    (lin L u 0).im/2 = ∫ t in Ioi (0:ℝ), linAxis L u t := by
  have hi : Integrable (fun t => (linearTerm L u 0 t).im) := (linear_int h hu.1 0).im
  have he : (∫ t, (linearTerm L u 0 t).im) = (lin L u 0).im :=
    integral_im (linear_int h hu.1 0)
  rw [← he,half_integral hi,div_eq_iff (by norm_num : (2:ℝ) ≠ 0),← integral_mul_const]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  have ht' : 0 < t := ht
  have hn := not_le.mpr (neg_lt_zero.mpr ht')
  simp only [linearTerm,flip,sub_zero,if_pos ht'.le,if_neg hn,J_even,
    hu.symmetric h abs_one (outer_bounds h),exp_conj,mul_im,ofReal_re,ofReal_im,
    neg_im,conj_im,linAxis]
  ring

theorem phase_partial (h : Certificate L) (hu : Solves outer L (h₀ L) 1 u)
    (hy : y ∈ Icc 0 π) (hb : 0 < b) :
    0 ≤ (∫ t in (0:ℝ)..b, linAxis L u t) + 2*(∫ t in (0:ℝ)..b, phaseTerm L u y t) := by
  have he := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    h.J_continuous.continuousOn (continuous_im.comp (path_cont u)).continuousOn
    (fun t _ => h.J_deriv t) (fun t _ => path_im_deriv u t)
    (h.Jprime_continuous.intervalIntegrable 0 b)
    ((continuous_im.comp u.continuous.cexp).intervalIntegrable 0 b)
  simp only [Function.comp_apply] at he
  have hi : Continuous (fun t => Jprime L t * (path u t).im) :=
    h.Jprime_continuous.mul (continuous_im.comp (path_cont u))
  have hh : (∫ t in (0:ℝ)..b, Jprime L t * (path u t).im) ≤
      2 * (∫ t in (0:ℝ)..b, phaseTerm L u y t) := by
    rw [intervalIntegral.integral_of_le hb.le,intervalIntegral.integral_of_le hb.le,
      ← integral_const_mul]
    refine setIntegral_mono_on (hi.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
      (((phaseTerm_int h hu y).mono_set Ioc_subset_Ioi_self).const_mul 2) measurableSet_Ioc ?_
    intro t ht
    have hp := phase_low (path_re_pos hu.1 ht.1) (path_im_pos h hu ht.1).le hy
    change Jprime L t * (path u t).im ≤ 2 * phaseTerm L u y t
    unfold phaseTerm
    linarith only [mul_le_mul_of_nonpos_left hp (h.Jprime_nonpos ht.1.le)]
  have hz : (path u 0).im = 0 := by simp [path]
  unfold linAxis
  rw [he,hz]
  linarith only [hh,mul_pos (h.J_pos b) (path_im_pos h hu hb)]

theorem axial_low (h : Certificate L) (hu : Solves outer L (h₀ L) 1 u)
    (hy : y ∈ Icc 0 π) : h₀ L + (y-π)/(2*π)*J L 0 ≤ axial L u y := by
  rw [axial_formula h hu,linAxis_eq h hu]
  refine le_add_of_nonneg_right (div_nonneg ?_ (by positivity))
  have hf := intervalIntegral_tendsto_integral_Ioi 0 (linAxis_int h hu) tendsto_id
  have hg := intervalIntegral_tendsto_integral_Ioi 0 (phaseTerm_int h hu y) tendsto_id
  refine ge_of_tendsto (hf.add (hg.const_mul 2)) ?_
  filter_upwards [eventually_gt_atTop 0] with b hb using phase_partial h hu hy hb

theorem axial_high (h : Certificate L) (hu : Solves outer L (h₀ L) 1 u)
    (ha : Slant A u) (hA : A ≤ 0.098) (hy : y ∈ Icc π (π+0.8)) :
    axial L u y ≤ h₀ L + A*(β L).arg + 0.00000001 + (y-π)/(2*π)*J L 0 := by
  have hl := (abs_le.mp (lin_im_refined h hu ha 0)).2
  have hb : (∫ t in Ioi (0:ℝ), phaseTerm L u y t) ≤ -(∫ t in Ioi (0:ℝ), Jprime L t)
      * 0.00000001 := by
    rw [← integral_neg,← integral_mul_const]
    have hi : IntegrableOn (fun t => -Jprime L t * 0.00000001) (Ioi 0) :=
      (h.Jprime_mass.1.neg.mul_const _).integrableOn
    refine setIntegral_mono_on (phaseTerm_int h hu y) hi measurableSet_Ioi ?_
    intro t ht
    have ht' : 0 < t := ht
    exact mul_le_mul_of_nonneg_left
      (phase_high (path_re_pos hu.1 ht') (path_im_pos h hu ht').le
        (path_slant (ha.mono hA hu.1) ht'.le) hy) (neg_nonneg.mpr (h.Jprime_nonpos ht'.le))
  rw [Jprime_tail h,neg_neg] at hb
  rw [axial_formula h hu]
  field_simp
  linarith only [hb,hl,(h.J_bounds 0).2.2,Real.pi_gt_three]

end TetrationEnergy.Single.Weld

import TetrationEnergy.Single.Welding.WeldConstants
import TetrationEnergy.Single.Welding.WeldEnds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-!
# The linear part of the signed logarithmic integral

After pairing t and −t it suffices to integrate by parts on [0,x].
The contribution from the rest of the half-line is J(x) Re γ(x).
This avoids any differentiation at the logarithmic singularity.
-/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Weld
open Set Complex MeasureTheory Filter Topology Fixed
open scoped Real ComplexConjugate
variable {L x t : ℝ} {u : Cb} {b : Box}

theorem Solves.mirror_self (h : Certificate L) (hu : Solves outer L (h₀ L) 1 u) :
    mirror u = u := BoundedContinuousFunction.ext fun x => by
  rw [mirror_apply,hu.symmetric h abs_one (outer_bounds h),conj_conj]

theorem Solves.path_neg (h : Certificate L) (hu : Solves outer L (h₀ L) 1 u) (t : ℝ) :
    path u (-t) = -conj (path u t) := by
  have he := path_mirror u (-t)
  rwa [hu.mirror_self h, neg_neg] at he

theorem path_re_deriv (u : Cb) (t : ℝ) :
    HasDerivAt (fun s => (path u s).re) (exp (u t)).re t :=
  Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (path_deriv u t)

theorem path_im_deriv (u : Cb) (t : ℝ) :
    HasDerivAt (fun s => (path u s).im) (exp (u t)).im t :=
  Complex.imCLM.hasFDerivAt.comp_hasDerivAt t (path_deriv u t)

theorem path_re_zero (u : Cb) : (path u 0).re = 0 := by simp [path]

theorem path_re_pos (hu : mapsBox b u) (ht : 0 < t) : 0 < (path u t).re :=
  (path_re_zero u) ▸ (path_seam hu).re_bijective.1 ht

theorem path_re_nonneg (hu : mapsBox b u) (ht : 0 ≤ t) : 0 ≤ (path u t).re :=
  (path_re_zero u) ▸ (path_seam hu).re_bijective.1.monotone ht

theorem Jprime_negative (h : Certificate L) (ht : 0 < t) : Jprime L t < 0 := by
  have he : 1-p t < p t := by
    have hp := Real.one_lt_exp_iff.mpr ht
    rw [sub_lt_iff_lt_add, p, ← add_div, lt_div_iff₀ (by positivity)]
    linarith
  have hba : Fixed.b L t < a L t := mul_lt_mul_of_pos_left he h.theta_mem.1
  exact mul_neg_of_pos_of_neg (h.velocity_pos t) (sub_neg.mpr
    (slopeF_decreasing (h.b_half t) (h.a_half t) hba))

theorem half_integral {f : ℝ → ℝ} (hf : Integrable f) :
    (∫ t, f t) = ∫ t in Ioi (0:ℝ), f t + f (-t) := by
  have hn : Integrable (fun t => f (-t)) := hf.comp_neg
  rw [integral_add hf.integrableOn hn.integrableOn,integral_comp_neg_Ioi,
    neg_zero,add_comm,← setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
      hf.integrableOn hf.integrableOn,Iic_union_Ioi,Measure.restrict_univ]

theorem Solves.lin_re (h : Certificate L) (hu : Solves outer L (h₀ L) 1 u)
    (hx : 0 ≤ x) : (lin L u x).re =
      -2 * ∫ t in (0:ℝ)..x, J L t * (exp (u t)).re := by
  have hi' : Integrable (fun t => (linearTerm L u x t).re) := (linear_int h hu.1 x).re
  have he : (∫ t, (linearTerm L u x t).re) = (lin L u x).re := integral_re (linear_int h hu.1 x)
  rw [← he,half_integral hi',
    intervalIntegral.integral_of_le hx,← integral_const_mul]
  have hi : ∀ᵐ t ∂volume.restrict (Ioi (0:ℝ)),
      (linearTerm L u x t).re + (linearTerm L u x (-t)).re =
      (Ioc 0 x).indicator (fun t => -2 * (J L t * (exp (u t)).re)) t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi,ae_restrict_of_ae (ae_diff x)] with t ht hn
    have ht' : 0 < t := ht
    have hneg : ¬ 0 ≤ -t-x := by linarith
    simp only [linearTerm,flip,if_neg hneg,J_even,hu.symmetric h abs_one (outer_bounds h),
      exp_conj,neg_re,mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero,conj_re]
    rcases lt_or_gt_of_ne hn with hl|hl
    · rw [indicator_of_mem (show t ∈ Ioc 0 x from ⟨ht',hl.le⟩),
        if_neg (not_le.mpr (sub_neg.mpr hl)),neg_re,mul_re,ofReal_re,ofReal_im]
      ring
    · rw [indicator_of_notMem (show t ∉ Ioc 0 x from fun h => hl.not_ge h.2),
        if_pos (sub_nonneg.mpr hl.le),mul_re,ofReal_re,ofReal_im]
      ring
  rw [integral_congr_ae hi,setIntegral_indicator measurableSet_Ioc,
    inter_eq_right.mpr Ioc_subset_Ioi_self]

theorem Jprime_tail (h : Certificate L) (x : ℝ) :
    (∫ t in Ioi x, Jprime L t) = -J L x := by
  have ht : Tendsto (J L) atTop (𝓝 0) := by
    simpa only [Function.comp_def,J_even] using
      (decay_left h tendsto_neg_atTop_atBot).1
  simpa only [zero_sub] using integral_Ioi_of_hasDerivAt_of_tendsto'
    (fun t _ => h.J_deriv t) (h.Jprime_mass.1.integrableOn (s := Ioi x)) ht

def capped (u : Cb) (x t : ℝ) := min (path u x).re (path u t).re

theorem capped_int (h : Certificate L) (hu : mapsBox b u) (hx : 0 ≤ x) :
    IntegrableOn (fun t => Jprime L t * capped u x t) (Ioi (0:ℝ)) := by
  have hc : Continuous (capped u x) := continuous_const.min (continuous_re.comp (path_cont u))
  refine ((h.Jprime_mass.1.abs.mul_const (path u x).re).integrableOn).mono'
    (h.Jprime_continuous.mul hc).aestronglyMeasurable.restrict ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have hp : 0 ≤ capped u x t := le_min (path_re_nonneg hu hx) (path_re_pos hu ht).le
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg hp]
  exact mul_le_mul_of_nonneg_left (min_le_left _ _) (abs_nonneg _)

theorem Solves.lin_capped (h : Certificate L) (hu : Solves outer L (h₀ L) 1 u)
    (hx : 0 ≤ x) :
    (lin L u x).re / 2 = ∫ t in Ioi (0:ℝ), Jprime L t * capped u x t := by
  have hi := capped_int h hu.1 hx
  have hs := (path_seam hu.1).re_bijective.1.monotone
  have hs' : (∫ t in (0:ℝ)..x, Jprime L t * capped u x t) =
      ∫ t in (0:ℝ)..x, Jprime L t * (path u t).re := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hx] at ht
    change Jprime L t * capped u x t = _
    rw [capped,min_eq_right (hs ht.2)]
  have ht' : (∫ t in Ioi x, Jprime L t * capped u x t) = -J L x * (path u x).re := by
    rw [← Jprime_tail h, ← integral_mul_const]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    change Jprime L t * capped u x t = _
    rw [capped,min_eq_left (hs (show x < t from ht).le)]
  have he := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    h.J_continuous.continuousOn (continuous_re.comp (path_cont u)).continuousOn
    (fun t _ => h.J_deriv t) (fun t _ => path_re_deriv u t)
    (h.Jprime_continuous.intervalIntegrable 0 x)
    ((continuous_re.comp u.continuous.cexp).intervalIntegrable 0 x)
  simp only [Function.comp_apply] at he
  rw [hu.lin_re h hx,he,path_re_zero,← intervalIntegral.integral_interval_add_Ioi hi
    (hi.mono_set (Ioi_subset_Ioi hx)),hs',ht']
  ring

end TetrationEnergy.Single.Weld

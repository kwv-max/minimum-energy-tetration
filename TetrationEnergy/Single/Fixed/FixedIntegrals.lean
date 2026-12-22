import TetrationEnergy.Single.Fixed.FixedTails
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! Absolute integrals of J and J'. The half-line estimates come from
the primitives J and (x - g x)/0.84 on finite intervals. -/

set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Fixed
open Real MeasureTheory Set Filter

private theorem both_sides {f : ℝ → ℝ} {c : ℝ} (hc : Continuous f)
    (he : ∀ t, |f (-t)| = |f t|) (hb : ∀ r : ℝ, 0 ≤ r → (∫ t in (0:ℝ)..r, |f t|) ≤ c) :
    Integrable f ∧ (∫ t : ℝ, |f t|) ≤ 2*c := by
  have hu : ∀ᶠ r : ℝ in atTop, (∫ t in -r..r, ‖f t‖) ≤ 2*c := by
    filter_upwards [eventually_ge_atTop (0:ℝ)] with r hr
    have hm : (∫ t in -r..(0:ℝ), |f t|) = ∫ t in (0:ℝ)..r, |f t| := by
      have ht := intervalIntegral.integral_comp_neg (fun t => |f t|) (a := 0) (b := r)
      simp only [neg_zero,he] at ht
      exact ht.symm
    simp only [Real.norm_eq_abs]
    rw [← intervalIntegral.integral_add_adjacent_intervals (hc.abs.intervalIntegrable (-r) 0)
      (hc.abs.intervalIntegrable 0 r),hm, two_mul]
    exact add_le_add (hb r hr) (hb r hr)
  have hi : Integrable f := integrable_of_intervalIntegral_norm_bounded (2*c)
    (fun _ => hc.integrableOn_Ioc) tendsto_neg_atTop_atBot tendsto_id hu
  refine ⟨hi,?_⟩
  simpa only [Real.norm_eq_abs] using
    le_of_tendsto (intervalIntegral_tendsto_integral hi.norm tendsto_neg_atTop_atBot tendsto_id) hu

namespace Certificate
variable {L : ℝ}

theorem J_continuous (h : Certificate L) : Continuous (J L) :=
  continuous_iff_continuousAt.mpr (fun x => (h.J_deriv x).continuousAt)

theorem Jprime_continuous (h : Certificate L) : Continuous (Jprime L) := by
  have ha : Continuous (a L) :=
    continuous_iff_continuousAt.mpr (fun x => (a_deriv L x).continuousAt)
  have hb : Continuous (b L) :=
    continuous_iff_continuousAt.mpr (fun x => (b_deriv L x).continuousAt)
  have hv : Continuous (velocity L) := by
    rw [show velocity L = (fun x => a L x * b L x / θ L) from funext h.velocity_eq]
    exact (ha.mul hb).div_const _
  have hf : ∀ x ∈ Ioo 0 (π/2), ContinuousAt slopeF x :=
    fun _ hx => (slopeF_deriv hx).continuousAt
  apply continuous_iff_continuousAt.mpr
  intro t
  exact hv.continuousAt.mul (((hf _ (h.a_half t)).comp ha.continuousAt).sub
    ((hf _ (h.b_half t)).comp hb.continuousAt))

theorem g_deriv_continuous (h : Certificate L) : Continuous (deriv (g L)) := by
  have he : deriv (g L) = (fun t => exp (-J L t)) := by
    funext t
    exact (h.g_deriv t).deriv.trans (h.exp_neg_J t).symm
  rw [he]
  exact continuous_exp.comp h.J_continuous.neg

theorem Jprime_mass (h : Certificate L) :
    Integrable (Jprime L) ∧ (∫ x : ℝ, |Jprime L x|) < 0.34 := by
  have he : ∀ t, |Jprime L (-t)| = |Jprime L t| := by
    intro t
    rw [Jprime_odd,abs_neg]
  have hb : ∀ r : ℝ, 0 ≤ r → (∫ t in (0:ℝ)..r, |Jprime L t|) ≤ J L 0 := by
    intro r hr
    have hh : (∫ t in (0:ℝ)..r, |Jprime L t|) = ∫ t in (0:ℝ)..r, -Jprime L t := by
      apply intervalIntegral.integral_congr
      intro x hx
      rw [uIcc_of_le hr] at hx
      exact abs_of_nonpos (h.Jprime_nonpos hx.1)
    rw [hh, intervalIntegral.integral_neg, intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ => h.J_deriv x) (h.Jprime_continuous.intervalIntegrable _ _)]
    linarith only [h.J_pos r]
  obtain ⟨hi,hh⟩ := both_sides h.Jprime_continuous he hb
  exact ⟨hi,hh.trans_lt (by linarith only [(h.J_bounds 0).2.2])⟩

theorem J_mass (h : Certificate L) :
    Integrable (J L) ∧ (∫ x : ℝ, |J L x|) < 0.76 := by
  have he : ∀ t, |J L (-t)| = |J L t| := by intro t; rw [J_even]
  have hb : ∀ r : ℝ, 0 ≤ r → (∫ t in (0:ℝ)..r, |J L t|) ≤ ℓ L/0.84 := by
    intro r hr
    have hc : Continuous (fun t => (1 - deriv (g L) t)/0.84) :=
      (continuous_const.sub h.g_deriv_continuous).div_const _
    have ht := intervalIntegral.integral_mono_on (μ := volume) hr
      (h.J_continuous.abs.intervalIntegrable 0 r) (hc.intervalIntegrable 0 r)
      (fun t _ => (abs_of_pos (h.J_pos t)).le.trans (h.J_by_deficit t))
    have hd (x : ℝ) : HasDerivAt (fun t => (t - g L t)/0.84)
        ((1 - deriv (g L) x)/0.84) x :=
      ((hasDerivAt_id' x).fun_sub (h.g_deriv x).differentiableAt.hasDerivAt).div_const _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
      (hc.intervalIntegrable 0 r), g_zero, sub_zero, zero_div, sub_zero] at ht
    exact ht.trans (div_le_div_of_nonneg_right (by linarith only [(h.seam_tail r).1])
      (by norm_num))
  obtain ⟨hi,hh⟩ := both_sides h.J_continuous he hb
  rw [← mul_div_assoc] at hh
  exact ⟨hi,hh.trans_lt h.seam_estimates.2.2⟩

end Certificate
end TetrationEnergy.Single.Fixed

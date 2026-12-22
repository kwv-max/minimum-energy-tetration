import TetrationEnergy.Single.Welding.WeldAxis

/-! Monotonicity and lower bounds on axial increments from a two-step
minorant of the phase derivative. -/
noncomputable section
namespace TetrationEnergy.Single.Weld
open Set Complex Fixed MeasureTheory
open scoped Real

variable {L t a A x y b d r s : ℝ} {u : Cb}

theorem phaseDensity_delta (h : Certificate L) (hu : Solves outer L (h₀ L) 1 u) (ht : 0 < t)
    (hxy : x ≤ y) (hr : r ≤ (Real.exp (path u t).re-1)/(Real.exp (path u t).re+1)) :
    -Jprime L t * r * (y-x) ≤ phaseDensity L u y t - phaseDensity L u x t := by
  have hd := mul_le_mul_of_nonneg_left (phase_delta (path_re_pos hu.1 ht) hxy hr)
    (neg_nonneg.mpr (h.Jprime_nonpos ht.le))
  unfold phaseDensity phaseTerm
  linarith only [hd]

theorem axial_mono (h : Certificate L) (hu : Solves outer L (h₀ L) 1 u) :
    Monotone (axial L u) := by
  intro x y hxy
  apply sub_nonneg.mp
  refine nonneg_of_mul_nonneg_right ?_ (by positivity : 0 < 2*π)
  rw [axial_change h hu]
  apply setIntegral_nonneg measurableSet_Ioi
  intro t ht
  simpa using phaseDensity_delta h hu ht hxy (rate_nonneg (path_re_pos hu.1 ht).le)

def rateStep (L b r : ℝ) := (Ioi b).indicator (fun t => -Jprime L t * r)

theorem rateStep_int (h : Certificate L) (b r : ℝ) :
    IntegrableOn (rateStep L b r) (Ioi (0:ℝ)) :=
  (h.Jprime_mass.1.neg.mul_const r).integrableOn.indicator measurableSet_Ioi

theorem rateStep_mass (h : Certificate L) (hb : 0 ≤ b) (r : ℝ) :
    (∫ t in Ioi (0:ℝ), rateStep L b r t) = r*J L b := by
  rw [rateStep,setIntegral_indicator measurableSet_Ioi,inter_eq_right.mpr (Ioi_subset_Ioi hb),
    integral_mul_const,integral_neg,Jprime_tail h,neg_neg,mul_comm]

theorem axial_rise (h : Certificate L) (hu : Solves outer L (h₀ L) 1 u)
    (ha : 0 < a) (hst : Steep a u)
    (hb : 0 ≤ b) (hd : b ≤ d)
    (hr : r ≤ (Real.exp (a*b)-1)/(Real.exp (a*b)+1))
    (hs : s ≤ (Real.exp (a*d)-1)/(Real.exp (a*d)+1)) (hxy : x ≤ y) :
    (r*J L b+(s-r)*J L d)/(2*π)*(y-x) ≤ axial L u y - axial L u x := by
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity),mul_comm _ (2*π),axial_change h hu,
    ← rateStep_mass h hb,← rateStep_mass h (hb.trans hd),
    ← integral_add (rateStep_int h b r) (rateStep_int h d (s-r)),← integral_mul_const]
  refine setIntegral_mono_on
    (((rateStep_int h b r).add (rateStep_int h d (s-r))).mul_const _)
    ((phaseDensity_int h hu y).sub (phaseDensity_int h hu x)) measurableSet_Ioi ?_
  intro t ht
  have ht' : 0 < t := ht
  have hrate := fun {m : ℝ} (hm : m ≤ t) =>
    rate_mono ((mul_le_mul_of_nonneg_left hm ha.le).trans (path_steep hst ht'.le))
  change (rateStep L b r t + rateStep L d (s-r) t) * (y-x) ≤
    phaseDensity L u y t - phaseDensity L u x t
  unfold rateStep
  by_cases hdt : d < t
  · rw [indicator_of_mem (show t ∈ Ioi b from hd.trans_lt hdt),
      indicator_of_mem (show t ∈ Ioi d from hdt),← mul_add,show r+(s-r)=s by ring]
    exact phaseDensity_delta h hu ht' hxy (hs.trans (hrate hdt.le))
  · rw [indicator_of_notMem (show t ∉ Ioi d from hdt),add_zero]
    by_cases hbt : b < t
    · rw [indicator_of_mem (show t ∈ Ioi b from hbt)]
      exact phaseDensity_delta h hu ht' hxy (hr.trans (hrate hbt.le))
    · rw [indicator_of_notMem (show t ∉ Ioi b from hbt)]
      simpa only [mul_zero] using
        phaseDensity_delta h hu ht' hxy (rate_nonneg (path_re_pos hu.1 ht').le)

end TetrationEnergy.Single.Weld

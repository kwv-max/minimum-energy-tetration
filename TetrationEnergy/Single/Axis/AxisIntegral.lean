import TetrationEnergy.Single.Axis.AxisInputs

/-! Elementary integral estimates on the axis. The function being
integrated decreases as the interval moves to the right. -/

set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Fixed.Axis
open Real Set MeasureTheory

structure Parameters where
  lo : ℝ
  hi : ℝ
  rate : ℝ
  drift : ℝ
  hL : ℝ
  hU : ℝ
  TL : ℝ
  TU : ℝ
  dL : ℝ
  dU : ℝ
  floor : ℝ

/-- Exponential profiles will be compared to these affine bounds for F. -/
structure Control (p : Parameters) (F : ℝ → ℝ) : Prop where
  continuous : ContinuousOn F (Icc 0 (2*π))
  mono : MonotoneOn F (Icc 0 (2*π))
  left : ∀ y ∈ Icc 0 π, p.lo+p.rate*(y-π) ≤ F y ∧ F y ≤ p.hi
  right : ∀ y ∈ Icc π (2*π), p.lo+p.drift*(y-π) ≤ F y
  short : ∀ y ∈ Icc π (π+0.8), F y ≤ p.hi+p.rate*(y-π)

variable {L A : ℝ} {F : ℝ → ℝ} {p : Parameters}

theorem Profile.control (h : Profile L A p.drift F) (hl : p.lo ≤ h₀ L)
    (hu : h₀ L + A*(β L).arg + 0.00000001 ≤ p.hi)
    (hr : J L 0 ≤ p.rate*(2*π)) : Control p F := by
  have hj := (div_le_iff₀ (by positivity : 0 < 2*π)).mpr hr
  refine ⟨h.continuous,h.mono,?_,?_,?_⟩
  · intro y hy
    constructor
    · apply le_trans _ (h.lower y hy)
      have he := mul_le_mul_of_nonpos_left hj (sub_nonpos.mpr hy.2)
      rw [div_mul_eq_mul_div,mul_div_assoc]
      linarith only [hl,he]
    have hm := h.mono (show y ∈ Icc 0 (2*π) from
      ⟨hy.1,by linarith only [hy.2,pi_pos]⟩) (show π ∈ Icc 0 (2*π) from
      ⟨pi_pos.le,by linarith only [pi_pos]⟩) hy.2
    have ht := h.upper π ⟨le_rfl,by linarith⟩
    rw [sub_self,zero_div,zero_mul,add_zero] at ht
    exact hm.trans (ht.trans hu)
  · intro y hy
    exact (add_le_add_left hl _).trans (h.upper_lower y hy)
  · intro y hy
    apply (h.upper y hy).trans
    have he := mul_le_mul_of_nonneg_left hj (sub_nonneg.mpr hy.1)
    rw [div_mul_eq_mul_div,mul_div_assoc]
    linarith only [hu,he]

def travel (F : ℝ → ℝ) (a b : ℝ) := ∫ y in a..b, exp (-F y)

namespace Control
variable {a b u v : ℝ}

theorem integrable (H : Control p F) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 2*π) :
    IntervalIntegrable (fun y => exp (-F y)) volume a b :=
  ContinuousOn.intervalIntegrable_of_Icc hab ((continuous_exp.comp_continuousOn H.continuous.neg).mono (Icc_subset_Icc ha hb))

theorem split (H : Control p F) (ha : 0 ≤ a) (hu : a ≤ u) (hv : u ≤ b) (hb : b ≤ 2*π) :
    travel F a u + travel F u b = travel F a b :=
  intervalIntegral.integral_add_adjacent_intervals
    (H.integrable ha hu (hv.trans hb)) (H.integrable (ha.trans hu) hv hb)

theorem enlarge (H : Control p F) (ha : 0 ≤ a) (h₁ : a ≤ u) (h₂ : u ≤ v)
    (h₃ : v ≤ b) (hb : b ≤ 2*π) : travel F u v ≤ travel F a b :=
  intervalIntegral.integral_mono_interval h₁ h₂ h₃
    (Filter.Eventually.of_forall fun x => (exp_pos (-F x)).le)
    (H.integrable ha (h₁.trans (h₂.trans h₃)) hb)

/-- Holding the length fixed, the integral decreases when the left
endpoint increases. -/
theorem shift (H : Control p F) (ha : 0 ≤ a) (hab : a ≤ b)
    (hu : 0 ≤ u) (hb : b+u ≤ 2*π) : travel F (a+u) (b+u) ≤ travel F a b := by
  unfold travel
  rw [← intervalIntegral.integral_comp_add_right]
  have hc : ContinuousOn (fun x => exp (-F (x+u))) (Icc a b) := by
    exact (continuous_exp.comp_continuousOn H.continuous.neg).comp (continuous_id.add continuous_const).continuousOn
      (fun x hx => ⟨by change 0 ≤ x+u; linarith only [ha,hx.1,hu],
        by change x+u ≤ 2*π; linarith only [hx.2,hb]⟩)
  have ht : b ≤ 2*π := by linarith only [hu,hb]
  refine intervalIntegral.integral_mono_on hab (ContinuousOn.intervalIntegrable_of_Icc hab hc)
    (H.integrable ha hab ht) ?_
  intro x hx
  apply exp_le_exp.mpr
  apply neg_le_neg
  exact H.mono ⟨ha.trans hx.1,hx.2.trans ht⟩
    ⟨add_nonneg (ha.trans hx.1) hu,by linarith only [hx.2,hb]⟩ (le_add_of_nonneg_right hu)

theorem scaled_le (H : Control p F) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 2*π)
    {g : ℝ → ℝ} (hg : Continuous g) (h : ∀ y ∈ Icc a b, exp (v-F y) ≤ g y) :
    exp v * travel F a b ≤ ∫ y in a..b, g y := by
  rw [travel,← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on hab ((H.integrable ha hab hb).const_mul _)
    (hg.intervalIntegrable _ _)
  intro x hx
  simpa only [exp_sub,exp_neg,div_eq_mul_inv] using h x hx

theorem le_scaled (H : Control p F) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 2*π)
    {g : ℝ → ℝ} (hg : Continuous g) (h : ∀ y ∈ Icc a b, g y ≤ exp (v-F y)) :
    (∫ y in a..b, g y) ≤ exp v * travel F a b := by
  rw [travel,← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on hab (hg.intervalIntegrable _ _)
    ((H.integrable ha hab hb).const_mul _)
  intro x hx
  simpa only [exp_sub,exp_neg,div_eq_mul_inv] using h x hx

end Control

end TetrationEnergy.Single.Fixed.Axis


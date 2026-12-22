import TetrationEnergy.Single.Height.Recover
import TetrationEnergy.Single.KneserUniqueness

/-! The normalization and local functional equations for the real
coordinate and its speed, with analytic germs at both endpoints. -/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single
open Set Filter Topology Fixed Orbit Weld

variable {L x : ℝ} {a b : ℝ → ℝ}

theorem IsKneserReal.germ (q : IsKneserReal L a) (h : Certificate L)
    (r : IsKneserReal L b) (hx : x ∈ Icc 0 1) : a =ᶠ[𝓝 x] b :=
  ((q.analytic x hx).frequently_eq_iff_eventually_eq (r.analytic x hx)).mp
    ((frequently_mem_iff_neBot.mpr (uniqueDiffOn_Icc zero_lt_one x hx).accPt).mono
      fun _ hy => q.unique h r hy)

namespace IsKneserReal
variable (q : IsKneserReal L a) (hl : L = Real.log 2 ∨ L = 1)
include q hl

theorem abel_near_zero : ∀ᶠ x in 𝓝 (0:ℝ), a (Real.exp (L*x)) = a x + 1 := by
  obtain ⟨u,c,v,h,_,p,s,_⟩ := stripAtlas_exists hl
  have hp := inside_sewing h p
  let T := spanT L u c
  let σ := Band.extended L u c
  have hr : Regular (Maps.X L T σ) :=
    ⟨fun w hw => (s.X_analytic (ball_subset_away _ hw)).differentiableAt.differentiableWithinAt,
     fun w hw => s.X_regular (ball_subset_away _ hw)⟩
  have hz : ((0:ℝ):ℂ) ∈ Maps.X L T σ '' disk :=
    ⟨0,Metric.mem_ball_self zero_lt_one,by rw [Complex.ofReal_zero];exact s.X_zero⟩
  have he {x : ℝ} (hx : x ∈ Icc 0 1) := q.germ h (s.real_kneser hp) hx
  have ht : Tendsto (fun t => Real.exp (L*t)) (𝓝 0) (𝓝 1) := by
    simpa using (show ContinuousAt (fun t => Real.exp (L*t)) (0:ℝ) by fun_prop).tendsto
  filter_upwards [Complex.continuous_ofReal.continuousAt.eventually
    (hr.open_image.eventually_mem hz),he (left_mem_Icc.mpr zero_le_one),
    ht.eventually (he (right_mem_Icc.mpr zero_le_one))] with x hx h₀ h₁
  exact h₁.trans (by simp only [s.alpha_abel _ hx,h₀]; ring)

theorem derivative_step : ∀ᶠ x in 𝓝 (0:ℝ),
    deriv a (Real.exp (L*x)) * (L * Real.exp (L*x)) = deriv a x := by
  have he : (fun x => a (Real.exp (L*x))) =ᶠ[𝓝 (0:ℝ)] fun x => a x + 1 :=
    q.abel_near_zero hl
  have ht : Tendsto (fun t => Real.exp (L*t)) (𝓝 0) (𝓝 1) := by
    simpa using (show ContinuousAt (fun t => Real.exp (L*t)) (0:ℝ) by fun_prop).tendsto
  filter_upwards [he.eventuallyEq_nhds,
    (q.analytic 0 (left_mem_Icc.mpr zero_le_one)).eventually_analyticAt,
    ht.eventually (q.analytic 1 (right_mem_Icc.mpr zero_le_one)).eventually_analyticAt]
    with x hx ha hb
  have hd := ((hasDerivAt_id' x).const_mul L).exp
  have hs := (hb.differentiableAt.hasDerivAt.comp x hd).congr_of_eventuallyEq hx.symm
  simpa only [one_mul,mul_one,mul_comm L] using hs.unique (ha.differentiableAt.hasDerivAt.add_const 1)

theorem julia_near_zero : ∀ᶠ x in 𝓝 (0:ℝ),
    deriv a 0 / deriv a (Real.exp (L*x)) = L * Real.exp (L*x) * (deriv a 0 / deriv a x) := by
  filter_upwards [q.derivative_step hl] with x hx
  have hn : L * Real.exp (L*x) ≠ 0 :=
    (mul_pos (certificate_of_base hl).root.Lpos (Real.exp_pos _)).ne'
  rw [← hx, div_mul_eq_div_div,mul_div_cancel₀ _ hn]

end IsKneserReal

variable (hl : L = Real.log 2 ∨ L = 1)
include hl

theorem kneser_speed_analytic : AnalyticOnNhd ℝ (kneserSpeed L) (Icc 0 1) :=
  fun x hx => analyticAt_const.div ((kneser_spec hl).analytic.deriv x hx)
    (((kneser_spec hl).data hl).2.2 x hx).ne'

theorem kneser_speed_endpoints : kneserSpeed L 0 = 1 ∧ kneserSpeed L 1 = L := by
  have hd := ((kneser_spec hl).data hl).2.2
  have he := ((kneser_spec hl).derivative_step hl).self_of_nhds
  simp only [mul_zero,Real.exp_zero,mul_one] at he
  exact ⟨div_self (hd 0 (left_mem_Icc.mpr zero_le_one)).ne',
    (div_eq_iff (hd 1 (right_mem_Icc.mpr zero_le_one)).ne').mpr (by rw [← he,mul_comm])⟩

theorem kneser_speed_julia : ∀ᶠ x in 𝓝 (0:ℝ),
    kneserSpeed L (Real.exp (L*x)) = L * Real.exp (L*x) * kneserSpeed L x :=
  (kneser_spec hl).julia_near_zero hl

end TetrationEnergy.Single

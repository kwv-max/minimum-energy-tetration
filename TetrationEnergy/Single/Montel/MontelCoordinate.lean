import TetrationEnergy.Single.Montel.MontelCharts
import TetrationEnergy.Single.Fourier.FourierCoordinates

/-!
# The common coordinate on the left end of the strip

Write t = exp z. The Cayley coordinate equals t times an analytic unit
with negative imaginary part at 0, hence its principal logarithm is
z plus a single analytic correction on the entire closed strip near
the left end. This supplies the exact shift in the Fourier estimate.
-/
noncomputable section
namespace TetrationEnergy.Single
open Set Filter Topology Metric Real
open scoped ComplexConjugate
variable {T L κ : ℝ} {X U : ℂ → ℂ}

namespace Corner
variable {a t z b : ℂ}

def parameter (a t : ℂ) : ℂ := (a-t)/(1-a*t)
def cayFactor (a t : ℂ) : ℂ := (1-a^2)/(2*a-(a^2+1)*t)

theorem parameter_zero (a : ℂ) : parameter a 0 = a := by simp [parameter]

theorem parameter_analytic (a : ℂ) : AnalyticAt ℂ (parameter a) 0 := by
  unfold parameter
  exact AnalyticAt.div (by fun_prop) (by fun_prop) (by simp)

theorem cayFactor_analytic (ha : a ≠ 0) : AnalyticAt ℂ (cayFactor a) 0 := by
  unfold cayFactor
  exact AnalyticAt.div analyticAt_const (by fun_prop) (by simp [ha])

theorem cayFactor_im (ha : ‖a‖ = 1) : (cayFactor a 0).im = -a.im := by
  have hn : a ≠ 0 := norm_ne_zero_iff.mp (ha.trans_ne one_ne_zero)
  have he : cayFactor a 0 = (a⁻¹-a)/2 := by
    unfold cayFactor
    field_simp
    ring
  rw [he, Complex.inv_eq_conj ha]
  simp
  ring

theorem cayFactor_identity (ha : a ≠ 0) :
    ∀ᶠ t in 𝓝 0, cay a (parameter a t) = t * cayFactor a t := by
  have hs : a+a ≠ 0 := by rw [← two_mul]; exact mul_ne_zero two_ne_zero ha
  have h1 : ContinuousAt (fun t => 1-a*t) 0 := by fun_prop
  have h2 : ContinuousAt (fun t => 2*a-(a^2+1)*t) 0 := by fun_prop
  have h3 : ContinuousAt (fun t => a + parameter a t) 0 :=
    continuousAt_const.add (parameter_analytic a).continuousAt
  filter_upwards [h1.eventually_ne (show 1-a*0 ≠ 0 by simp),
    h2.eventually_ne (show 2*a-(a^2+1)*0 ≠ 0 by simp [ha]),
    h3.eventually_ne (show a+parameter a 0 ≠ 0 by rw [parameter_zero]; exact hs)] with t h1 h2 h3
  rw [cay, cayFactor, ← mul_div_assoc, div_eq_div_iff h3 h2, parameter]
  field_simp
  ring

theorem lifted_power (hz : z ∈ Strip.closedStrip) (hi : t.im < 0) (b : ℂ) :
    (Complex.exp z * t) ^ b = Complex.exp (b*z) * Complex.exp (Complex.log t * b) := by
  have hn : t ≠ 0 := fun e => hi.ne (by rw [e, Complex.zero_im])
  have hm : (Complex.log t).im < 0 := by rw [Complex.log_im]; exact Complex.arg_neg_iff.mpr hi
  have hl : Complex.log (Complex.exp z * t) = z + Complex.log t := by
    have h1 : -π < (z + Complex.log t).im := by
      rw [Complex.add_im]
      linarith [Complex.neg_pi_lt_log_im t, hz.1]
    have h2 : (z + Complex.log t).im ≤ π := by
      rw [Complex.add_im]
      linarith [hz.2]
    simpa only [Complex.exp_add, Complex.exp_log hn] using Complex.log_exp h1 h2
  rw [Complex.cpow_def_of_ne_zero (mul_ne_zero (Complex.exp_ne_zero _) hn), hl, add_mul,
    mul_comm z b, Complex.exp_add]

theorem strip_near_left {p : ℂ → Prop} (hp : ∀ᶠ t in 𝓝 (0 : ℂ), p t) :
    ∃ R : ℝ, ∀ z : ℂ, z.re ≤ R → p (Complex.exp z) := by
  obtain ⟨r, hr, h⟩ := Metric.eventually_nhds_iff_ball.mp hp
  refine ⟨Real.log r - 1, fun z hz => h _ ?_⟩
  rw [mem_ball_zero_iff, Complex.norm_exp, ← Real.lt_log_iff_exp_lt hr]
  linarith

end Corner

open Corner

theorem WeldedCharts.common (h : WeldedCharts L κ T X U) (hc : Fixed.Certificate L) :
    Strip.CommonCoordinate T (Strip.delta (Fixed.u L) (Fixed.δ L)) X (image L X) := by
  let a := circleMap 0 1 T
  let b := Fixed.β L
  have ha : a ∈ corners T := by simp [a, corners]
  have hi : 0 < a.im := by
    unfold a
    rw [circleMap_zero_im, one_mul]
    exact sin_pos_of_pos_of_lt_pi h.angle.1 h.angle.2
  have hmul : multiplier a b = (L : ℂ) * X a := by
    rw [multiplier_upper hc hi, show X a = Fixed.P L from h.upper]
  obtain ⟨ξ, hw, he⟩ := h.linearized_at hc ha rfl hmul
  obtain ⟨B, hB, hBn, hform⟩ := hw.normal_forms.1
  let g := hw.analytic.hasStrictDerivAt.localInverse _ _ _ hw.regular
  let S := {z | g (ξ z) = z}
  have hS : S ∈ 𝓝 (X a) := hw.analytic.hasStrictDerivAt.eventually_left_inverse hw.regular
  have hinj : InjOn ξ S := (show LeftInvOn g ξ S from fun _ hz => hz).injOn
  have hY : image L X a = X a := by
    unfold image
    rw [show X a = Fixed.P L from h.upper, hc.root.fixed]
  have hX := h.continuousX a (mem_closedBall_zero_iff.mpr hw.point.le)
  have hYc : ContinuousWithinAt (image L X) (closedBall (0 : ℂ) 1) a :=
    (continuousWithinAt_const.mul hX).cexp
  have hXY : ∀ᶠ w in 𝓝 a, w ∈ closedBall (0 : ℂ) 1 →
      X w ∈ S ∧ image L X w ∈ S ∧
      ξ (image L X w) = (L : ℂ)*X a * ξ (X w) := by
    apply eventually_nhdsWithin_iff.mp
    exact (hX.tendsto.eventually hS).and
      ((hYc.tendsto.eventually (by rw [hY]; exact hS)).and (hX.eventually he))
  have he0 : parameter a 0 = a := parameter_zero _
  have hp := parameter_analytic a
  have hpt : Tendsto (parameter a) (𝓝 0) (𝓝 a) := by simpa only [he0] using hp.continuousAt.tendsto
  have hfa := cayFactor_analytic hw.ne_zero
  have hfi : (cayFactor a 0).im < 0 := by rw [cayFactor_im hw.point]; exact neg_neg_of_pos hi
  have hfc : ContinuousAt (fun t => (cayFactor a t).im) 0 :=
    Complex.continuous_im.continuousAt.comp hfa.continuousAt
  let A := fun t => Complex.exp (Complex.log (cayFactor a t) * b) * B (parameter a t)
  have hA : AnalyticAt ℂ A 0 := ((hfa.clog (Or.inr hfi.ne)).mul analyticAt_const).cexp.mul
    ((show AnalyticAt ℂ B (parameter a 0) by rwa [he0]).comp hp)
  have hAn : A 0 ≠ 0 := mul_ne_zero (Complex.exp_ne_zero _) (by rwa [he0])
  have hb : b ≠ 0 := hc.beta_ne
  have hd : Complex.exp (b * Strip.delta (Fixed.u L) (Fixed.δ L)) = (L : ℂ)*X a := by
    have hδ : Strip.delta (Fixed.u L) (Fixed.δ L) = Fixed.Λ L / b := Complex.re_add_im _
    rw [hδ, mul_div_cancel₀ _ hb, hc.root.exp_lambda, show X a = Fixed.P L from h.upper]
  obtain ⟨R, hR⟩ := strip_near_left ((hpt.eventually hXY).and ((hpt.eventually hform).and
    ((cayFactor_identity hw.ne_zero).and (hfc.eventually (gt_mem_nhds hfi)))))
  refine Strip.CommonCoordinate.of_linearized (C := A 0) (B := fun t => A t / A 0)
    (R := R) hb hinj (hA.div analyticAt_const hAn) (div_self hAn) ?_
  intro z hz hr
  have hz' := Strip.chi_mem_away h.angle hz
  have hne : Strip.chi T z ≠ a := fun e => hz'.2 (e.symm ▸ ha)
  obtain ⟨h1, h2, h3, h4⟩ := hR z hr
  obtain ⟨hX', hY', he'⟩ := h1 hz'.1
  refine ⟨hX', hY', ?_, by rw [hd]; exact he'⟩
  change ξ (X (parameter a (Complex.exp z))) = _
  rw [h2 (mem_closedBall_zero_iff.mp hz'.1) hne, h3, lifted_power hz h4]
  rw [← mul_div_assoc, eq_div_iff hAn]
  unfold A b
  ring

end TetrationEnergy.Single

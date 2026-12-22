import TetrationEnergy.Single.Geometry.MapsLifts

/-!
# A symmetric extended strip coordinate

The derivative limit is imposed only at the left end, uniformly in the
height. Reflection gives the other end. Together with strict positivity
on the finite part this gives a uniform lower bound, so horizontal
surjectivity need not be assumed.
-/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Maps
open Set Filter Topology Metric Real Warp
open Complex (I)
open scoped ComplexConjugate
variable {L T x y : ℝ} {σ : ℂ → ℂ} {w v : ℂ}

abbrev slab (T : ℝ) := closedFlat (T-π) (T+2*π)
abbrev leftEnd (T : ℝ) := comap Complex.re atBot ⊓ 𝓟 (slab T)
abbrev rightEnd (T : ℝ) := comap Complex.re atTop ⊓ 𝓟 (slab T)

/-- Analytic data on the full three-strip extension.
Only the first derivative limit is needed for the corner estimates. -/
structure Extension (L T : ℝ) (σ : ℂ → ℂ) : Prop where
  certificate : Fixed.Certificate L
  angle : T ∈ Ioo (0 : ℝ) π
  analytic : AnalyticOnNhd ℂ σ (slab T)
  positive : ∀ v ∈ slab T, 0 < (deriv σ v).re
  left : Tendsto (deriv σ) (leftEnd T) (𝓝 (Fixed.β L))
  reflect : ∀ v ∈ slab T, σ (-conj v) = -conj (σ v)
  pole : σ (π*I) = π*I
  center : σ (((π+2*T : ℝ) : ℂ)*I) = ((π+2*Fixed.θ L : ℝ) : ℂ)*I

theorem slabX (hv : v ∈ closedFlat (T+π) (T+2*π)) : v ∈ slab T :=
  ⟨le_trans (by linarith [pi_pos] : T-π ≤ T+π) hv.1, hv.2⟩

theorem slabY (hv : v ∈ closedFlat (T-π) T) : v ∈ slab T :=
  ⟨hv.1, le_trans hv.2 (by linarith [pi_pos])⟩

theorem slabZ (hv : v ∈ closedFlat T (T+π)) : v ∈ slab T :=
  ⟨le_trans (by linarith [pi_pos] : T-π ≤ T) hv.1, le_trans hv.2 (by linarith [pi_pos])⟩

theorem pole_mem (hT : T ∈ Ioo (0 : ℝ) π) : (π:ℂ)*I ∈ closedFlat T (T+π) := by
  simp only [closedFlat, mem_setOf, Complex.mul_I_im, Complex.ofReal_re, mem_Icc]
  exact ⟨hT.2.le, le_add_of_nonneg_left hT.1.le⟩

namespace Extension
variable (e : Extension L T σ)
include e

theorem deriv_ne (hv : v ∈ slab T) : deriv σ v ≠ 0 := ne_of_re (e.positive _ hv)

theorem row_reflect (hy : y ∈ Icc (T-π) (T+2*π)) (x : ℝ) :
    σ (point (-x) y) = -conj (σ (point x y)) := by
  rw [← e.reflect _ (point_closedFlat.mpr hy)]
  congr 1
  apply Complex.ext <;> simp

theorem axis_re (hy : y ∈ Icc (T-π) (T+2*π)) : (σ (point 0 y)).re = 0 := by
  have hr := congrArg Complex.re (e.row_reflect hy 0)
  simp only [neg_zero, Complex.neg_re, Complex.conj_re] at hr
  linarith

theorem deriv_row_reflect (hy : y ∈ Icc (T-π) (T+2*π)) (x : ℝ) :
    deriv σ (point (-x) y) = conj (deriv σ (point x y)) := by
  have h (u : ℝ) := (e.analytic (point u y) (point_closedFlat.mpr hy)).hasStrictDerivAt
  have hg : HasDerivAt (fun u : ℝ => -u) (-1) x := (hasDerivAt_id' x).neg
  apply Complex.ext
  · have hd := (horizontal_re (h (-x))).hasDerivAt.comp x hg
    have he : HasDerivAt (fun u : ℝ => -(σ (point u y)).re)
        ((deriv σ (point (-x) y)).re * -1) x := by
      apply hd.congr_of_eventuallyEq
      exact Eventually.of_forall fun u => by simp [e.row_reflect hy]
    simpa using he.unique (horizontal_re (h x)).hasDerivAt.neg
  · have hd := (horizontal_im (h (-x))).hasDerivAt.comp x hg
    have he : HasDerivAt (fun u : ℝ => (σ (point u y)).im)
        ((deriv σ (point (-x) y)).im * -1) x := by
      apply hd.congr_of_eventuallyEq
      exact Eventually.of_forall fun u => by simp [e.row_reflect hy]
    have hh := he.unique (horizontal_im (h x)).hasDerivAt
    rw [Complex.conj_im]
    linarith

theorem deriv_reflect (hv : v ∈ slab T) : deriv σ (-conj v) = conj (deriv σ v) := by
  have hh := e.deriv_row_reflect (y := v.im) hv v.re
  rw [point_parts, show point (-v.re) v.im = -conj v by apply Complex.ext <;> simp] at hh
  exact hh

theorem deriv_pole_real :
    ((deriv σ (π*I)).re : ℂ) = deriv σ (π*I) := by
  have he := congrArg Complex.im (e.deriv_reflect (slabZ (pole_mem e.angle)))
  rw [show -conj ((π:ℂ)*I) = π*I by simp, Complex.conj_im] at he
  apply Complex.ext
  · rfl
  rw [Complex.ofReal_im]
  linarith

theorem uniform_lower : ∃ c > 0, ∀ v ∈ slab T, c ≤ (deriv σ v).re := by
  have h₀ : 0.5 < (Fixed.β L).re := by linarith [e.certificate.d.1]
  have hl : ∀ᶠ z in leftEnd T, 0.5 < (deriv σ z).re :=
    (Complex.continuous_re.continuousAt.tendsto.comp e.left).eventually (lt_mem_nhds h₀)
  obtain ⟨R, hR⟩ := eventually_atBot.mp (eventually_comap.mp (eventually_inf_principal.mp hl))
  have he (z : ℂ) (hz : z ∈ slab T) (hx : z.re ≤ R) : 0.5 < (deriv σ z).re :=
    hR _ hx z rfl hz
  let S := {z : ℂ | z.re ∈ Icc (-|R|) |R| ∧ z ∈ slab T}
  have hc : IsCompact S := isCompact_Icc.reProdIm isCompact_Icc
  have hn : S.Nonempty := ⟨point 0 T, by simp [S, slab, pi_pos.le]⟩
  have ht : ContinuousOn (fun z => (deriv σ z).re) S :=
    Complex.continuous_re.comp_continuousOn
      (e.analytic.deriv.continuousOn.mono fun _ hz => hz.2)
  obtain ⟨z,hz,hm⟩ := hc.exists_isMinOn hn ht
  refine ⟨min 0.5 (deriv σ z).re, lt_min (by norm_num) (e.positive _ hz.2), fun v hv => ?_⟩
  by_cases h : v.re ≤ -|R|
  · exact (min_le_left _ _).trans (he v hv (h.trans (neg_abs_le _))).le
  by_cases h' : |R| ≤ v.re
  · have hv' : -conj v ∈ slab T := by
      simpa [slab, closedFlat] using hv
    have hx := he _ hv' (by simp only [Complex.neg_re, Complex.conj_re]; linarith [neg_abs_le R])
    rw [e.deriv_reflect hv, Complex.conj_re] at hx
    exact (min_le_left _ _).trans hx.le
  exact (min_le_right _ _).trans (hm (show v ∈ S from
    ⟨⟨(lt_of_not_ge h).le,(lt_of_not_ge h').le⟩,hv⟩))

theorem vertical : ∃ c, Vertical (fun _ => T-π) (fun _ => T+2*π) c σ := by
  obtain ⟨c,hc,hl⟩ := e.uniform_lower
  exact ⟨c, continuous_const, continuous_const, fun _ => by linarith [pi_pos],
    e.analytic.continuousOn, fun v hv => (e.analytic _ (flat_subset _ _ hv)).differentiableAt
      |>.differentiableWithinAt, hc, fun _ hv => hl _ (flat_subset _ _ hv)⟩

theorem horizontal : Horizontal (T-π) (T+2*π) σ := by
  obtain ⟨_, h⟩ := e.vertical
  exact h.toHorizontal

theorem left_re : Tendsto (fun v => (σ v).re) (leftEnd T) atBot := by
  obtain ⟨c,h⟩ := e.vertical
  apply tendsto_atBot.mpr
  intro b
  apply eventually_inf_principal.mpr
  apply eventually_comap.mpr
  filter_upwards [eventually_le_atBot (min 0 (b/c))] with r hr v hv hz
  subst r
  have hgap := h.row_gap (y := v.im) hz (le_min_iff.mp hr).1
  rw [Warp.horizontal, Warp.horizontal, e.axis_re hz, point_parts] at hgap
  linarith [(le_div_iff₀ h.positive).mp (le_min_iff.mp hr).2]

theorem right_re : Tendsto (fun v => (σ v).re) (rightEnd T) atTop := by
  obtain ⟨c,h⟩ := e.vertical
  apply Filter.tendsto_atTop.mpr
  intro b
  apply eventually_inf_principal.mpr
  apply eventually_comap.mpr
  filter_upwards [eventually_ge_atTop (max 0 (b/c))] with r hr v hv hz
  subst r
  have hgap := h.row_gap (y := v.im) hz (max_le_iff.mp hr).1
  rw [Warp.horizontal, Warp.horizontal, e.axis_re hz, point_parts] at hgap
  linarith [(div_le_iff₀ h.positive).mp (max_le_iff.mp hr).2]

end Extension
end TetrationEnergy.Single.Maps

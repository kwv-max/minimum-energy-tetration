import TetrationEnergy.Single.Rate.Rescale.BlowJump
import TetrationEnergy.Single.Rate.Rescale.WindowChartMultiplier
import TetrationEnergy.Single.Rate.Fourier.PairQuotient

/-!
# Quantitative jump on a straightened band

The disk quotient contributes exponential decay in the order times the
disk depth. The physical remainder decays exponentially in the order
itself, so it satisfies the same estimate along the whole end.
-/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Rate.EndParam
open Set Filter Topology Real
open Complex (I)

variable {L κ T d u δ ν a b : ℝ} {D σ : ℂ} {X Y U W H S : ℂ → ℂ} {D₀ : ℝ → ℝ}

/-- On the interior strip the inverse square-root weight stays bounded. -/
theorem chart_ratio_bound (p : EndParam T D X Y) (ha : 0 < a) (hb : b < π) :
    ∃ E : ℝ, 0 < E ∧ ∀ᶠ z in leftward, z.im ∈ Ioo a b →
      √(‖diskFactor T (p.chart z)‖ / depth (p.chart z)) ≤ E := by
  obtain ⟨m,hm,hmin⟩ := p.back_sine ha hb
  have ht := sin_pos_of_mem_Ioo p.angle
  refine ⟨√(sin T / m),by positivity,?_⟩
  filter_upwards [p.back_strip ha hb,hmin] with z hz hmin hz'
  rw [p.chart_eq,← inv_div,chi_depth_ratio p.angle (Strip.open_subset_closed (hz hz')),inv_div]
  exact Real.sqrt_le_sqrt (div_le_div_of_nonneg_left ht.le hm (hmin hz'))

private theorem quotient_error (h : DiskGeometry T d X) (hL : 0 < L)
    (hs : Profile L T d X H S) {n : ℕ} (v : Data n) (hg : v.Glued L)
    {w : ℂ} (hw : w ∈ disk) {B E r : ℝ}
    (hB : gauge L T X S n v ≤ B * decay ν n)
    (hE : √(‖diskFactor T w‖ / depth w) ≤ E) (hr : r ≤ depth w/2) :
    ‖second L X S v w - first X S v w‖ ≤
      √2 * B * E * decay ν n * exp (-((n:ℝ)+1)*r) := by
  have hN : 0 ≤ gauge L T X S n v := Real.sqrt_nonneg _
  have hB' := hN.trans hB
  have he := difference_bound_exp h hL hs v hg (z := w) (half_pos (depth_pos hw))
    (by linarith only [depth_le_gap w])
  rw [norm_sub_rev]
  apply he.trans
  have h₁ := Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hr
    (show -((n:ℝ)+1) ≤ 0 by linarith))
  have h₂ := mul_le_mul (mul_le_mul_of_nonneg_left hB (Real.sqrt_nonneg 2))
    hE (Real.sqrt_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) hB')
  exact (mul_le_mul h₁ h₂ (by positivity) (exp_pos _).le).trans_eq (by ring)

theorem jump_estimate (p : EndParam T D X (image L X)) (e : Escape L κ T ν X S)
    (h : Atlas L κ T d u δ X U W D₀) (hL : 0 < L)
    (hs : Profile L T d X H S) (hσ : σ.re = (ν-2)+1)
    (he : σ*D = 2*(π:ℂ)*I) (ha : 0 < a) (hb : b < π) :
    ∃ R c C : ℝ, p.RegularBand a b R ∧ 0 < c ∧ 0 < C ∧ ∀ i,
      ∀ z ∈ halfBand a b R, z+D ∈ halfBand a b R →
        ‖p.weighted σ (first X S (e.data i)) (z+D) - p.weighted σ (first X S (e.data i)) z‖ ≤
          C * decay ν (e.order i) * exp ((ν-2)*z.re) *
            exp (-c*((e.order i:ℝ)+1)*exp z.re) := by
  have hx : AnalyticOnNhd ℂ X disk :=
    fun z hz => h.inside.analytic z (ball_subset_away _ hz)
  have hy : AnalyticOnNhd ℂ (image L X) disk :=
    fun z hz => (analyticAt_const.mul (hx z hz)).cexp
  obtain ⟨R₀,hR₀⟩ := p.regular_left ha hb
  obtain ⟨M,hM,hm⟩ := image_inv_deriv_bound h.inside hL
  obtain ⟨A,α,hA,hα,hov⟩ := e.overlap_bound h
  obtain ⟨B,hB,hg⟩ := e.bounds
  obtain ⟨E,hE,hE'⟩ := p.chart_ratio_bound ha hb
  obtain ⟨m,_,hm',_,hdepth⟩ := p.depth_bounds ha hb
  obtain ⟨F,hF,hF'⟩ := p.multiplier_exp_upper (by linarith [e.exponent]) hσ
  obtain ⟨R₁,hR₁⟩ := cut_left (hE'.and (hdepth.and hF'))
  let R := min R₀ (min R₁ 0)
  let c := min α (m/2)
  have hR : p.RegularBand a b R := hR₀.mono (min_le_left _ _)
  have hc : 0 < c := lt_min hα (half_pos hm')
  refine ⟨R,c,F*(√2*B*E + A*M),hR,hc,by positivity,?_⟩
  intro i z hz hz'
  have hal := hR.aligned hx hy hz hz'
  have hcut := lt_of_lt_of_le hz.2 (min_le_right R₀ (min R₁ 0))
  obtain ⟨h₁,h₂,h₃⟩ := hR₁ z (hcut.trans_le (min_le_left _ _))
  have hf : ‖p.multiplier σ z‖ ≤ F * exp ((ν-2)*z.re) :=
    h₃ ⟨by linarith [hz.1.1],by linarith [hz.1.2]⟩
  have hr : c * exp z.re ≤ depth (p.chart z)/2 := by
    have hh := mul_le_mul_of_nonneg_right (min_le_right α (m/2)) (exp_pos z.re).le
    exact hh.trans (by linarith only [(h₂ hz.1).1])
  have hg' := quotient_error h.inside hL hs (e.data i) (e.glued i) hal.1
    (hg i).1 (h₁ hz.1) hr
  have ht : c * exp z.re ≤ α :=
    (mul_le_of_le_one_right hc.le (exp_le_one_iff.mpr
      (hcut.le.trans (min_le_right _ _)))).trans (min_le_left _ _)
  have hu : exp (-α*((e.order i:ℝ)+1)) ≤ exp (-((e.order i:ℝ)+1)*(c*exp z.re)) := by
    rw [neg_mul, mul_comm α, ← neg_mul]
    exact exp_le_exp.mpr (mul_le_mul_of_nonpos_left ht (by linarith))
  have hv := (hov i _ hal.overlap).trans (mul_le_mul_of_nonneg_left hu
    (show 0 ≤ A * decay ν (e.order i) by unfold decay; positivity))
  have hd : 0 < decay ν (e.order i) := by unfold decay; positivity
  have hv' := mul_le_mul hv (hm _ hal.1) (norm_nonneg _) (by positivity)
  rw [p.weighted_jump hs he hal,norm_mul,div_eq_mul_inv]
  apply (mul_le_mul hf (norm_sub_le _ _) (norm_nonneg _) (by positivity)).trans
  rw [norm_mul]
  apply (mul_le_mul_of_nonneg_left (add_le_add hg' hv') (by positivity)).trans_eq
  rw [show -c*((e.order i:ℝ)+1)*exp z.re = -((e.order i:ℝ)+1)*(c*exp z.re) by ring]
  ring

end TetrationEnergy.Single.Rate.EndParam

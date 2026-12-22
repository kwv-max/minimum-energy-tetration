import TetrationEnergy.Single.Rate.Rescale.BlowUniform

/-!
# Decay of the limiting field on the half strip

The limit is periodic. Its descent to the filled disk has zero constant
term because the tilted averages vanish. Consequently the full exponential
decay rate is available throughout the original half strip.
-/

set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Rate.BlowFamily
open Set Filter Topology Metric
open Complex (I)
open scoped Real

variable {a b R y : ℝ} {D σ : ℂ} {E : ℕ → ℂ → ℂ} {f g : ℂ → ℂ}

theorem limit_analytic (h : BlowFamily a b R y D E)
    (ht : TendstoLocallyUniformlyOn E f atTop (halfBand a b R)) :
    AnalyticOnNhd ℂ f (halfBand a b R) := by
  have ho := halfBand_open a b R
  exact (ht.differentiableOn (Eventually.of_forall fun i => (h.analytic i).differentiableOn)
    ho).analyticOnNhd ho

theorem limit_bound (h : BlowFamily a b R y D E)
    (ht : TendstoLocallyUniformlyOn E f atTop (halfBand a b R)) :
    ∃ C : ℝ, 0 < C ∧ ∀ z ∈ halfBand a b R, ‖f z‖ ≤ C := by
  obtain ⟨C,hC,hb⟩ := h.bound
  exact ⟨C,hC,fun _ hz => le_of_tendsto (ht.tendsto_at hz).norm
    (Eventually.of_forall fun i => hb i _ hz)⟩

theorem limit_periodic (h : BlowFamily a b R y D E)
    (ht : TendstoLocallyUniformlyOn E f atTop (halfBand a b R)) :
    ∀ z ∈ halfBand a b R, z+D ∈ halfBand a b R → f (z+D) = f z := by
  intro z hz hw
  exact sub_eq_zero.mp (tendsto_nhds_unique ((ht.tendsto_at hw).sub (ht.tendsto_at hz))
    (h.jump.tendsto_at (show z ∈ _ from ⟨hz,hw⟩)))

theorem limit_mean (h : BlowFamily a b R y D E)
    (ht : TendstoLocallyUniformlyOn E f atTop (halfBand a b R))
    (x : ℝ) (hx : x < R - |D.re|) : tilted D (fun w => f (w + (y:ℂ)*I)) x = 0 :=
  tendsto_nhds_unique (blow_tilted_limit h.period h.low h.high hx ht
    (Eventually.of_forall fun i => (h.analytic i).continuousOn)) (h.mean.tendsto_at hx)

/-- The vanishing tilted mean determines the value at the puncture. -/
theorem limit_constant_zero (h : BlowFamily a b R y D E) (hσ : 0 < σ.re)
    (ht : TendstoLocallyUniformlyOn E f atTop (halfBand a b R))
    (hg : ContinuousAt g 0) (he : ∀ z ∈ halfBand a b R, f z = g (Complex.exp (σ*z))) :
    g 0 = 0 := by
  by_contra hne
  have hpos := norm_pos_iff.mpr hne
  have hh : ∀ᶠ q in 𝓝[≠] (0:ℂ), ‖g q - g 0‖ < ‖g 0‖/2 := by
    have hh' := hg.continuousWithinAt (s := ({0}ᶜ : Set ℂ))
    simpa only [dist_eq_norm_sub] using Metric.tendsto_nhds.mp hh'.tendsto _ (half_pos hpos)
  obtain ⟨r,hr⟩ := period_eventually a b hσ hh
  let u := min R r
  have hu : u ≤ R := min_le_left _ _
  have hf : ContinuousOn f (halfBand a b u) :=
    (h.limit_analytic ht).continuousOn.mono (halfBand_mono hu)
  have hb (z : ℂ) (hz : z ∈ halfBand a b u) : ‖f z - g 0‖ ≤ ‖g 0‖/2 := by
    rw [he z (halfBand_mono hu hz)]
    exact (hr z (halfBand_mono (min_le_right _ _) hz)).le
  obtain ⟨x,hx⟩ := exists_lt (u - |D.re|)
  have hm := blow_tilted_sub_le h.period h.low h.high hx hf hb
  rw [h.limit_mean ht x (by linarith),zero_sub,norm_neg] at hm
  linarith

/-- Periodic descent of any locally uniform limit, normalized by the mean. -/
theorem limit_descends (h : BlowFamily a b R y D E)
    (hs : σ * D = 2 * (π:ℂ) * I) (hσ : 0 < σ.re)
    (ht : TendstoLocallyUniformlyOn E f atTop (halfBand a b R)) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g 0 ∧ g 0 = 0 ∧
      ∀ z ∈ halfBand a b R, f z = g (Complex.exp (σ*z)) := by
  obtain ⟨g,hg,he⟩ := periodic_end_on_image h.period h.width hs hσ hσ
    (h.limit_analytic ht) (h.limit_periodic ht) (by simpa using h.limit_bound ht)
  have ha := hg 0 (mem_insert _ _)
  exact ⟨g,ha,h.limit_constant_zero hσ ht ha.continuousAt he,he⟩

/-- For bounded input, positivity of the real part already suffices.
The uniform bound extends the estimate up to the original real cutoff. -/
theorem decay_all (h : BlowFamily a b R y D E)
    (hs : σ * D = 2 * (π:ℂ) * I) (hσ : 0 < σ.re)
    (ht : TendstoLocallyUniformlyOn E f atTop (halfBand a b R)) :
    ∃ C : ℝ, 0 < C ∧ ∀ z ∈ halfBand a b R, ‖f z‖ ≤ C * Real.exp (σ.re*z.re) := by
  obtain ⟨g,ha,hg,he⟩ := h.limit_descends hs hσ ht
  obtain ⟨C,r,hC,_,hb⟩ := period_remainder hσ ha he
  obtain ⟨B,hB,hu⟩ := h.limit_bound ht
  refine ⟨max C (B / Real.exp (σ.re*r)),by positivity,?_⟩
  intro z hz
  rcases lt_or_ge z.re r with hl|hr
  · have hh := hb z ⟨hz.1,hl⟩
    rw [hg,sub_zero] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
  · apply (hu z hz).trans
    rw [← div_le_iff₀ (Real.exp_pos _)]
    exact le_max_of_le_right (div_le_div_of_nonneg_left hB.le (Real.exp_pos _)
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hr hσ.le)))

theorem decay (h : BlowFamily a b R y D E)
    (hs : σ * D = 2 * (π:ℂ) * I) (he : 1 < σ.re)
    (ht : TendstoLocallyUniformlyOn E f atTop (halfBand a b R)) :
    ∃ C r : ℝ, 0 < C ∧ r ≤ R ∧ ∀ z ∈ halfBand a b r,
      ‖f z‖ ≤ C * Real.exp (σ.re*z.re) := by
  obtain ⟨C,hC,hb⟩ := h.decay_all hs (zero_lt_one.trans he) ht
  exact ⟨C,R,hC,le_rfl,hb⟩

end TetrationEnergy.Single.Rate.BlowFamily

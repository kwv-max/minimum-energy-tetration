import TetrationEnergy.Single.Montel.MontelEndpoint
import TetrationEnergy.Single.Fixed.FixedCoordinate

/-!
# Obtaining the corner conditions along a single line

It suffices to know the strip representation of X along a single
interior horizontal line far to the left. The real derivative of the
strip coordinate tends to Re β, strictly between zero and one. The
mean value theorem then supplies both convergence to the endpoint
and the linear separation used in the removable-singularity argument.
-/
noncomputable section
namespace TetrationEnergy.Single
open Set Filter Topology Metric Real
open scoped ComplexConjugate
variable {L κ T y : ℝ} {X U σ : ℂ → ℂ}

namespace Corner

private theorem line_bounds {f f' : ℝ → ℝ} (C : ℝ)
    (hf : ∀ᶠ x in atBot, HasDerivAt f (f' x) x ∧ f' x ∈ Ioo 0.6 0.9) :
    ∀ᶠ x in atBot, x + C ≤ f x ∧ f x ≤ x/2 := by
  obtain ⟨A, ha⟩ := eventually_atBot.mp hf
  filter_upwards [eventually_lt_atBot A, eventually_le_atBot (10*(f A - 0.9*A - C)),
    eventually_le_atBot (10*(0.6*A - f A))] with x hx hx1 hx2
  have hc : ContinuousOn f (Icc x A) := fun t ht => (ha t ht.2).1.continuousAt.continuousWithinAt
  obtain ⟨t, ht, he⟩ := exists_hasDerivAt_eq_slope f f' hx hc (fun t ht => (ha t ht.2.le).1)
  have hl := (ha t ht.2.le).2
  rw [he, mem_Ioo, lt_div_iff₀ (sub_pos.mpr hx), div_lt_iff₀ (sub_pos.mpr hx)] at hl
  constructor <;> linarith [hl.1, hl.2]

private theorem parameter_bound (T y : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x in atBot,
      ‖Strip.chi T (Strip.delta x y) - circleMap 0 1 T‖ ≤ C * exp x := by
  have ht : Tendsto (fun x => Complex.exp (Strip.delta x y)) atBot (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simpa only [Complex.norm_exp, Strip.delta_re] using Real.tendsto_exp_atBot
  obtain ⟨C, hc⟩ := Asymptotics.isBigO_iff.mp
    (parameter_analytic (circleMap 0 1 T)).differentiableAt.hasDerivAt.isBigO_sub
  refine ⟨max 1 C, zero_lt_one.trans_le (le_max_left _ _), ?_⟩
  filter_upwards [ht.eventually hc] with x hx
  apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right _ C) (exp_pos x).le)
  simpa only [parameter_zero, sub_zero, Complex.norm_exp, Strip.delta_re] using! hx

theorem line_interior (hT : T ∈ Ioo (0 : ℝ) π) (hy : y ∈ Ioo (0 : ℝ) π) :
    Tendsto (fun x => Strip.chi T (Strip.delta x y)) atBot
      (𝓝[ball (0 : ℂ) 1] (circleMap 0 1 T)) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨Strip.chi_tendsto_left T y, Eventually.of_forall ?_⟩
  intro x
  exact Strip.chi_mem_disk hT (by simpa [Strip.openStrip] using hy)

/-- Here σ includes the constant imaginary translation of the selected line. -/
theorem line_estimate (hc : Fixed.Certificate L)
    (hσ : ∀ᶠ x : ℝ in atBot, DifferentiableAt ℂ σ (x : ℂ))
    (hd : Tendsto (fun x : ℝ => deriv σ (x : ℂ)) atBot (𝓝 (Fixed.β L)))
    (he : ∀ᶠ x : ℝ in atBot,
      X (Strip.chi T (Strip.delta x y)) = Fixed.J₀ L (σ x)) :
    Tendsto (fun x => X (Strip.chi T (Strip.delta x y))) atBot (𝓝 (Fixed.P L)) ∧
    ∀ᶠ x in atBot, ‖Strip.chi T (Strip.delta x y) - circleMap 0 1 T‖ ≤
      ‖X (Strip.chi T (Strip.delta x y)) - Fixed.P L‖ := by
  obtain ⟨C, hC, hb⟩ := parameter_bound T y
  have hg : ∀ᶠ x : ℝ in atBot, HasDerivAt (fun t : ℝ => (σ t).re) (deriv σ (x : ℂ)).re x ∧
      (deriv σ (x : ℂ)).re ∈ Ioo 0.6 0.9 := by
    have hi : (Fixed.β L).re ∈ Ioo (0.6 : ℝ) 0.9 :=
      ⟨by linarith [hc.d.1], by linarith [hc.d.2]⟩
    filter_upwards [hσ, (Complex.continuous_re.continuousAt.tendsto.comp hd).eventually
      (isOpen_Ioo.mem_nhds hi)] with x hx ht
    exact ⟨hx.hasDerivAt.real_of_complex, ht⟩
  have hl := line_bounds (Real.log C) hg
  have ht : Tendsto (fun x : ℝ => (σ x).re) atBot atBot := by
    apply tendsto_atBot.mpr
    intro t
    filter_upwards [hl, eventually_le_atBot (2*t)] with x hx hx'
    linarith [hx.2]
  have ht' : Tendsto (fun x : ℝ => Complex.exp (σ x)) atBot (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simpa only [Complex.norm_exp] using! Real.tendsto_exp_atBot.comp ht
  have hn : ∀ᶠ x : ℝ in atBot, 1 + Complex.exp (σ x) ≠ 0 :=
    (ht'.const_add 1).eventually_ne (show (1 : ℂ) + 0 ≠ 0 by simp)
  have hXp : Tendsto (fun x => X (Strip.chi T (Strip.delta x y))) atBot (𝓝 (Fixed.P L)) := by
    have hlim := ((ht'.const_mul (conj (Fixed.P L))).const_add (Fixed.P L)).div
      (ht'.const_add 1) (by simp)
    rw [mul_zero, add_zero, add_zero, div_one] at hlim
    apply hlim.congr'
    filter_upwards [he, hn] with x hx hn'
    rw [hx, Fixed.coordinate_eq L hn']
    rfl
  have hp : 1 < ‖Fixed.P L - conj (Fixed.P L)‖ := by
    apply lt_of_lt_of_le _ (Complex.im_le_norm _)
    rw [Complex.sub_im, Complex.conj_im]
    change 1 < Fixed.Y L - -Fixed.Y L
    linarith [hc.Y_range.1]
  refine ⟨hXp, ?_⟩
  filter_upwards [he, hn, hb, hl, (hXp.sub_const (conj (Fixed.P L))).norm.eventually
    (lt_mem_nhds hp)] with x hx hn' hb' hl' hp'
  rw [hx] at hp' ⊢
  have heq := congrArg norm (hc.cross_ratio hn')
  rw [norm_div, Complex.norm_exp, norm_sub_rev (Fixed.P L)] at heq
  have hne : 0 < ‖Fixed.J₀ L (σ x) - conj (Fixed.P L)‖ := zero_lt_one.trans hp'
  rw [(div_eq_iff hne.ne').mp heq]
  apply hb'.trans
  have hle := exp_le_exp.mpr hl'.1
  rw [exp_add, exp_log hC, mul_comm] at hle
  exact hle.trans (le_mul_of_one_le_right (exp_pos _).le hp'.le)

end Corner
/-- A single interior line with the prescribed derivative limit suffices for
all local corner hypotheses, including the common coordinate. -/
theorem WeldedCharts.of_strip (hc : Fixed.Certificate L)
    (hT : T ∈ Ioo (0 : ℝ) π) (hx : X 0 = 0) (hu : U 0 = κ)
    (hX : ContinuousOn X (closedBall (0 : ℂ) 1))
    (hU : ContinuousOn U (closedBall (0 : ℂ) 1))
    (ha : ∀ z ∈ away T, AnalyticAt ℂ X z) (ha' : ∀ z ∈ away T, AnalyticAt ℂ U z)
    (hn : ∀ z ∈ away T, deriv X z ≠ 0) (hn' : ∀ z ∈ away T, exteriorJac U z ≠ 0)
    (hs : ∀ z ∈ ball (0 : ℂ) 1, X (conj z) = conj (X z))
    (harc : ∀ z ∈ sphere (0 : ℂ) 1 \ corners T, U z = z * arcChart L T X z (conj z))
    (hy : y ∈ Ioo (0 : ℝ) π)
    (hσ : ∀ᶠ x : ℝ in atBot, DifferentiableAt ℂ σ (x : ℂ))
    (hd : Tendsto (fun x : ℝ => deriv σ (x : ℂ)) atBot (𝓝 (Fixed.β L)))
    (he : ∀ᶠ x : ℝ in atBot, X (Strip.chi T (Strip.delta x y)) = Fixed.J₀ L (σ x)) :
    WeldedCharts L κ T X U := by
  obtain ⟨ht, hb⟩ := Corner.line_estimate hc hσ hd he
  have hi := Corner.line_interior hT hy
  have hm := circleMap_mem_closedBall (0 : ℂ) zero_le_one T
  have hP : X (circleMap 0 1 T) = Fixed.P L :=
    tendsto_nhds_unique (((hX _ hm).mono ball_subset_closedBall).tendsto.comp hi) ht
  have hf : ∃ᶠ z in 𝓝[ball (0 : ℂ) 1] (circleMap 0 1 T),
      ‖z - circleMap 0 1 T‖ ≤ ‖X z - X (circleMap 0 1 T)‖ := by
    rw [hP]
    exact hi.frequently hb.frequently
  refine ⟨hT, hx, hu, hX, hU, ha, ha', hn, hn', hP, ?_,
    fun _ hz => arcs_of_open_arcs hT hX hU harc hz, ?_⟩
  · rw [← conj_circleMap_zero, reflect_closed hX hs hm, hP]
  · intro a h
    rcases h with rfl | h
    · exact hf
    rw [Set.mem_singleton_iff.mp h, ← conj_circleMap_zero, reflect_closed hX hs hm]
    have ht' : Tendsto (conj : ℂ → ℂ) (𝓝[ball (0 : ℂ) 1] (circleMap 0 1 T))
        (𝓝[ball (0 : ℂ) 1] (conj (circleMap 0 1 T))) := by
      apply Complex.continuous_conj.continuousAt.continuousWithinAt.tendsto_nhdsWithin
      intro z hz
      simpa [mem_ball_zero_iff] using hz
    apply ht'.frequently
    apply hf.mp
    filter_upwards [self_mem_nhdsWithin] with z hz hle
    rw [hs z hz, ← map_sub, ← map_sub, Complex.norm_conj, Complex.norm_conj]
    exact hle

end TetrationEnergy.Single

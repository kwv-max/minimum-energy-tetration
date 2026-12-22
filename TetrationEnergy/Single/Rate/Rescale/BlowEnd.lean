import TetrationEnergy.Single.Rate.Rescale.BlowEndJump

/-!
# Exclusion of a corner witness

One of the two rescaled fields vanishes along any sequence escaping to
the left. Interior angles follow from the strip limit. At an edge a single
period shift takes the point to an interior angle. The two original
weighted values are both large, contradicting this vanishing.
-/

set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Rate
open Set Filter Topology Real Metric
open Complex (I)

variable {L κ T d u δ ν t : ℝ} {X U W H S : ℂ → ℂ} {A : ℝ → ℝ}
    {D σ : ℂ} {ψ : ℕ → ℕ} {z : ℕ → ℂ}

theorem EndParam.closed_zero (p : EndParam T D X (image L X)) (e : Escape L κ T ν X S)
    (h : Atlas L κ T d u δ X U W A) (hL : 0 < L) (hs : Profile L T d X H S)
    (hσ : σ.re = (ν-2)+1) (he : σ * D = 2 * (π:ℂ) * I) (hd : D.im ∈ Ioo (0:ℝ) π)
    (hblow : ∀ a b : ℝ, 0 < a → b < π → D.im < b-a → ∃ R y : ℝ,
      p.RegularBand a b R ∧ BlowFamily a b R y D (fun i => p.weighted σ (e.F i)))
    (hψ : Tendsto ψ atTop atTop) (hz : Tendsto z atTop leftward)
    (hi : Tendsto (fun i => (z i).im) atTop (𝓝 t)) (ht : t ∈ Icc (0:ℝ) π)
    (hw : ∀ᶠ i in atTop, p.back (z i) ∈ Strip.openStrip) :
    Tendsto (fun i => p.weighted σ (e.F (ψ i)) (z i)) atTop (𝓝 0) ∨
      Tendsto (fun i => p.weighted σ (e.G (ψ i)) (z i)) atTop (𝓝 0) := by
  have hx : AnalyticOnNhd ℂ X disk :=
    fun w h' => h.inside.analytic w (ball_subset_away _ h')
  have hy : AnalyticOnNhd ℂ (image L X) disk :=
    fun w h' => (analyticAt_const.mul (hx w h')).cexp
  have hal := p.aligned_left hx hy
  rcases ht.1.eq_or_lt with h₀ | h₀
  · subst t
    have hz' : Tendsto (fun i => z i+D) atTop leftward := (leftward_add D).comp hz
    have hi' : Tendsto (fun i => (z i+D).im) atTop (𝓝 D.im) := by
      simpa only [Complex.add_im,zero_add] using hi.add_const D.im
    obtain ⟨hw',hf,_⟩ := p.interior_zero e hσ hd.2 hblow hψ hz' hi' hd
    have ha : ∀ᶠ i in atTop, p.Aligned (z i) := by
      filter_upwards [hz.eventually hal,hw,hw'] with i h₁ h₂ h₃ using h₁ h₂ h₃
    have hj := p.jump_along e h hL hs hσ he hψ hz hi ht ha
    right
    simpa only [sub_sub_cancel,sub_zero] using hf.sub hj
  rcases ht.2.eq_or_lt with hπ | hπ
  · subst t
    have hz' : Tendsto (fun i => z i-D) atTop leftward := (leftward_add (-D)).comp hz
    have hi' : Tendsto (fun i => (z i-D).im) atTop (𝓝 (π-D.im)) := hi.sub_const D.im
    have ht' : π-D.im ∈ Ioo (0:ℝ) π := ⟨sub_pos.mpr hd.2,sub_lt_self _ hd.1⟩
    obtain ⟨hw',_,hg⟩ := p.interior_zero e hσ hd.2 hblow hψ hz' hi' ht'
    have ha : ∀ᶠ i in atTop, p.Aligned (z i-D) := by
      filter_upwards [hz'.eventually hal,hw',hw] with i h₁ h₂ h₃
      exact h₁ h₂ (by rwa [sub_add_cancel])
    have hj := p.jump_along e h hL hs hσ he hψ hz' hi' ⟨ht'.1.le,ht'.2.le⟩ ha
    left
    simpa only [sub_add_cancel,add_zero] using hj.add hg
  exact Or.inl (p.interior_zero e hσ hd.2 hblow hψ hz hi ⟨h₀,hπ⟩).2.1

theorem Escape.limit_ne_corner (e : Escape L κ T ν X S) (p : EndParam T D X (image L X))
    (h : Atlas L κ T d u δ X U W A) (hL : 0 < L) (hs : Profile L T d X H S)
    (hσ : σ.re = (ν-2)+1) (he : σ * D = 2 * (π:ℂ) * I) (hd : D.im ∈ Ioo (0:ℝ) π)
    (hblow : ∀ a b : ℝ, 0 < a → b < π → D.im < b-a → ∃ R y : ℝ,
      p.RegularBand a b R ∧ BlowFamily a b R y D (fun i => p.weighted σ (e.F i))) :
    e.limit ≠ Maps.a T := by
  intro hlim
  let ζ := fun i => Maps.logParam T (e.w i)
  have hm (i : ℕ) : ζ i ∈ Strip.closedStrip :=
    Maps.logParam_mem p.angle (ball_subset_away _ (e.mem i))
  have hleft : Tendsto ζ atTop leftward := by
    have hw : Tendsto e.w atTop (𝓝[away T] (Maps.a T)) :=
      tendsto_nhdsWithin_iff.mpr ⟨hlim ▸ e.converges,
        Eventually.of_forall fun i => ball_subset_away _ (e.mem i)⟩
    exact tendsto_comap_iff.mpr ((Maps.logParam_left p.angle).comp hw)
  obtain ⟨t,ht,φ,hφ,hi⟩ := isCompact_Icc.tendsto_subseq (x := fun i => (ζ i).im)
    (s := Icc (0:ℝ) π) hm
  have hψ := hφ.tendsto_atTop
  have hr := hleft.comp hψ
  let s := fun i => p.forward (ζ (φ i))
  have hz : Tendsto s atTop leftward := p.forward_left.comp hr
  have hi' : Tendsto (fun i => (s i).im) atTop (𝓝 t) := by
    have hb := Complex.continuous_im.continuousAt.tendsto.comp (p.forward_small.comp hr)
    simpa only [s,EndParam.forward,Complex.add_im,Complex.zero_im,add_zero,Function.comp_def]
      using hi.add hb
  have hw : ∀ᶠ i in atTop, p.back (s i) ∈ Strip.openStrip := by
    filter_upwards [hr.eventually p.back_forward] with i h'
    rw [show p.back (s i) = ζ (φ i) from h']
    exact Maps.logParam_open p.angle (e.mem _)
  obtain ⟨C,_,hc⟩ := p.multiplier_lower (by linarith [e.exponent] : 0 < ν-2) hσ
  have hbig : ∀ᶠ i in atTop,
      1/4 ≤ C * ‖p.weighted σ (e.F (φ i)) (s i)‖ ∧
      1/4 ≤ C * ‖p.weighted σ (e.G (φ i)) (s i)‖ := by
    filter_upwards [hr.eventually hc,hr.eventually p.chart_forward,hψ.eventually e.large_second]
      with i h₁ h₂ h₃
    have heq : Strip.chi T (ζ (φ i)) = e.w (φ i) :=
      Maps.chi_logParam p.angle (ball_subset_away _ (e.mem _))
    have hc' : p.chart (s i) = e.w (φ i) := h₂.trans heq
    have hlow := h₁ (hm (φ i))
    change window T (ν-2) (Strip.chi T (ζ (φ i))) ≤ C * ‖p.multiplier σ (s i)‖ at hlow
    rw [heq] at hlow
    have hu (G : ℂ → ℂ) : window T (ν-2) (e.w (φ i)) * ‖G (e.w (φ i))‖ ≤
        C * ‖p.weighted σ G (s i)‖ := by
      rw [EndParam.weighted,norm_mul,hc',← mul_assoc]
      exact mul_le_mul_of_nonneg_right hlow (norm_nonneg _)
    exact ⟨(show (1:ℝ)/4 ≤ 1/2 by norm_num).trans ((e.large _).trans (hu _)),h₃.trans (hu _)⟩
  rcases p.closed_zero e h hL hs hσ he hd hblow hψ hz hi' ht hw with hf|hg
  · have hbad := ge_of_tendsto (hf.norm.const_mul C) (hbig.mono fun _ h => h.1)
    norm_num at hbad
  · have hbad := ge_of_tendsto (hg.norm.const_mul C) (hbig.mono fun _ h => h.2)
    norm_num at hbad

end TetrationEnergy.Single.Rate

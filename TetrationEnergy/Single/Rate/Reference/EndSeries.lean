import TetrationEnergy.Single.Rate.Reference.EndBounds

/-! Control of a velocity in a periodic end chart. -/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Rate.EndParam
open Set Filter Topology Metric Real
open Complex (I)
variable {T : ℝ} {D : ℂ} {X Y : ℂ → ℂ} (p : EndParam T D X Y)


variable {a b R B : ℝ} {s σ : ℂ} {S H : ℂ → ℂ}

def velocity (S : ℂ → ℂ) (s : ℂ) := S (p.chart s) / deriv p.chart s

theorem RegularBand.analytic {p : EndParam T D X Y} (h : p.RegularBand a b R)
    (ha : AnalyticOnNhd ℂ S disk) :
    AnalyticOnNhd ℂ (p.velocity S) (halfBand a b R) := by
  intro s hs
  obtain ⟨hw,hp,hd,_⟩ := h s hs
  exact ((ha _ hw).comp hp).div hp.deriv hd

theorem RegularBand.period {p : EndParam T D X Y} (h : p.RegularBand a b R)
    (hx : AnalyticOnNhd ℂ X disk) (hy : AnalyticOnNhd ℂ Y disk)
    (hn : ∀ w ∈ disk, deriv Y w ≠ 0)
    (hl : ∀ w ∈ disk, H (X w) = S w * deriv X w)
    (hr : ∀ w ∈ disk, H (Y w) = S w * deriv Y w)
    (hs : s ∈ halfBand a b R) (ht : s+D ∈ halfBand a b R) :
    p.velocity S (s+D) = p.velocity S s := by
  have h₁ := h _ hs
  have h₂ := h _ ht
  have hu := hr _ h₁.1
  rw [h.matching hs ht,hl _ h₂.1] at hu
  rw [velocity,velocity,div_eq_div_iff h₂.2.2.1 h₁.2.2.1]
  apply mul_right_cancel₀ (hn _ h₁.1)
  rw [mul_assoc,mul_comm (deriv p.chart s),h.dmatching hx hy hs ht,
    ← mul_assoc,hu,mul_right_comm]

theorem chart_bound {F : ℂ → ℂ} (ha : 0 < a) (hb : b < π) (hab : a < b)
    (hB : 0 < B) (hg : DiskGrowth T B F) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ s in leftward, s.im ∈ Ioo a b → ‖F (p.chart s)‖ ≤ C := by
  obtain ⟨t,ht,ht'⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr (by linarith : a/2 ≤ (b+π)/2)) Real.continuous_sin.continuousOn
  have hp := Real.sin_pos_of_pos_of_lt_pi
    (show 0 < t by linarith [ht.1]) (by linarith [ht.2])
  have hp' := Real.sin_pos_of_pos_of_lt_pi p.angle.1 p.angle.2
  refine ⟨B * √(sin T / sin t),by positivity,?_⟩
  filter_upwards [p.back_strip ha hb,p.back_im ha hb] with s hs hi h
  rw [p.chart_eq]
  apply (hg.norm_le hB.le (Strip.chi_mem_disk p.angle (hs h))).trans
  rw [Strip.chi_ratio p.angle (hs h)]
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
    (div_le_div_of_nonneg_left hp'.le hp (ht' (hi h)))) hB.le

theorem velocity_bound {F : ℂ → ℂ} (ha : 0 < a) (hb : b < π) (hab : a < b)
    (hB : 0 < B) (hg : DiskGrowth T B F) :
    ∃ C R : ℝ, 0 < C ∧ ∀ s ∈ halfBand a b R,
      ‖p.velocity F s‖ ≤ C * Real.exp (-s.re) := by
  obtain ⟨C,hC,hg'⟩ := p.chart_bound ha hb hab hB hg
  obtain ⟨c,_,hc,_,hd⟩ := p.deriv_bounds
  obtain ⟨R,hR⟩ := cut_left (hg'.and hd)
  refine ⟨C/c,R,by positivity,fun s hs => ?_⟩
  have h := hR s hs.2
  rw [velocity,norm_div,Real.exp_neg,← div_eq_mul_inv,show C / c / Real.exp s.re = C / (c * Real.exp s.re) by ring]
  exact div_le_div₀ hC.le (h.1 hs.1) (by positivity) h.2.1

def Series (σ : ℂ) (S : ℂ → ℂ) : Prop :=
  ∃ (g : ℂ → ℂ) (a b R : ℝ), AnalyticAt ℂ g 0 ∧ 0 < a ∧ b < π ∧ a < b ∧
    ∀ z ∈ halfBand a b R, p.velocity S z = g (Complex.exp (σ*z))

theorem series_of_bound (hd : 0 < D.im) (hw : D.im < b-a)
    (hs : σ * D = 2 * (π:ℂ) * I) (he : 1 < σ.re)
    (ha : 0 < a) (hb : b < π)
    (hx : AnalyticOnNhd ℂ X disk) (hy : AnalyticOnNhd ℂ Y disk)
    (hn : ∀ w ∈ disk, deriv Y w ≠ 0)
    (hl : ∀ w ∈ disk, H (X w) = S w * deriv X w)
    (hr : ∀ w ∈ disk, H (Y w) = S w * deriv Y w)
    (hf : AnalyticOnNhd ℂ S disk)
    (hg : ∃ C R : ℝ, 0 < C ∧ ∀ s ∈ halfBand a b R,
      ‖p.velocity S s‖ ≤ C * Real.exp (-s.re)) : p.Series σ S := by
  obtain ⟨C,R,hC,hg⟩ := hg
  obtain ⟨r,h⟩ := p.regular_left ha hb
  have h' := h.mono (min_le_left r R)
  obtain ⟨g,hg',r',he'⟩ := periodic_end hd hw hs he (h'.analytic hf)
    (fun _ => h'.period hx hy hn hl hr)
    ⟨C,hC,fun z hz => hg z (halfBand_mono (min_le_right r R) hz)⟩
  exact ⟨g,a,b,r',hg',ha,hb,by linarith,he'⟩

theorem Series.congr {f g : ℂ → ℂ} {p : EndParam T D X Y} (hf : p.Series σ f) (he : EqOn f g disk) :
    p.Series σ g := by
  obtain ⟨u,a,b,R,hu,ha,hb,hab,hs⟩ := hf
  obtain ⟨r,hr⟩ := p.regular_left ha hb
  refine ⟨u,a,b,min r R,hu,ha,hb,hab,fun z hz => ?_⟩
  have hw := (hr z (halfBand_mono (min_le_left _ _) hz)).1
  rw [← hs z (halfBand_mono (min_le_right _ _) hz),velocity,velocity,he hw]

end TetrationEnergy.Single.Rate.EndParam

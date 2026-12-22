import TetrationEnergy.Single.Rate.Rescale.Blow
import TetrationEnergy.Single.Rate.Rescale.BlowJump
import TetrationEnergy.Single.Rate.Rescale.WindowChartMultiplier

/-!
# Transport along a sequence at the end of the strip

Along a shifted pair, the physical remainder is uniformly small on the
overlap. The multiplier and reciprocal derivative stay bounded even when
the base approaches the lower edge. Inside the strip the weighted gap
also tends to zero, giving the same limit for both rescaled fields.
-/

set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Rate.EndParam
open Set Filter Topology Real Metric
open Complex (I)

variable {L κ T d u δ ν t : ℝ} {X U W H S : ℂ → ℂ} {A : ℝ → ℝ}
    {D σ : ℂ} {ψ : ℕ → ℕ} {z : ℕ → ℂ}
    (p : EndParam T D X (image L X)) (e : Escape L κ T ν X S)

theorem jump_along (h : Atlas L κ T d u δ X U W A) (hL : 0 < L)
    (hs : Profile L T d X H S) (hσ : σ.re = (ν-2)+1)
    (he : σ * D = 2 * (π:ℂ) * I)
    (hψ : Tendsto ψ atTop atTop) (hz : Tendsto z atTop leftward)
    (hi : Tendsto (fun i => (z i).im) atTop (𝓝 t)) (ht : t ∈ Icc (0:ℝ) π)
    (hal : ∀ᶠ i in atTop, p.Aligned (z i)) :
    Tendsto (fun i => p.weighted σ (e.F (ψ i)) (z i+D) -
      p.weighted σ (e.G (ψ i)) (z i)) atTop (𝓝 0) := by
  have hq : 0 < ν-2 := by linarith [e.exponent]
  obtain ⟨C,hC,hc⟩ := p.multiplier_exp_upper hq hσ
  obtain ⟨M,_,hm⟩ := image_inv_deriv_bound h.inside hL
  have hrem := blow_small_apply ((e.overlap_small h).seq_tendstoUniformlyOn ψ hψ)
    le_rfl (u := fun i => image L X (p.chart (z i))) (hal.mono fun _ ha => ha.overlap)
  have hb := (hrem.norm.mul_const M).const_mul C
  simp only [norm_zero,zero_mul,mul_zero] at hb
  refine squeeze_zero_norm' ?_ hb
  filter_upwards [hal,hz.eventually hc,
    hi.eventually (Icc_mem_nhds (show -1 < t by linarith [ht.1]) (lt_add_of_le_of_pos ht.2
      zero_lt_one)),(re_leftward.comp hz).eventually (eventually_le_atBot 0)]
    with i ha hc' hi' hr
  have hu : ‖p.multiplier σ (z i)‖ ≤ C :=
    (hc' hi').trans (mul_le_of_le_one_right hC.le
      (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hq.le hr)))
  rw [Escape.F,Escape.G,p.scaled_jump hs he ha,norm_mul,norm_neg,div_eq_mul_inv,norm_mul]
  exact mul_le_mul hu (mul_le_mul_of_nonneg_left (hm _ ha.1) (norm_nonneg _))
    (by positivity) hC.le

private theorem band_around (ht : t ∈ Ioo (0:ℝ) π) (hd : D.im < π) :
    ∃ a b : ℝ, 0 < a ∧ b < π ∧ D.im < b-a ∧ t ∈ Ioo a b := by
  obtain ⟨a,ha,ha'⟩ := exists_between (lt_min ht.1 (sub_pos.mpr hd))
  obtain ⟨b,hb,hb'⟩ := exists_between (max_lt ht.2
    (show a + D.im < π from lt_sub_iff_add_lt.mp (lt_min_iff.mp ha').2))
  exact ⟨a,b,ha,hb',by linarith [(max_lt_iff.mp hb).2],
    (lt_min_iff.mp ha').1,(max_lt_iff.mp hb).1⟩

/-- The vanishing at interior angles holds for both physical charts. -/
theorem interior_zero (hσ : σ.re = (ν-2)+1) (hd : D.im < π)
    (hblow : ∀ a b : ℝ, 0 < a → b < π → D.im < b-a → ∃ R y : ℝ,
      p.RegularBand a b R ∧ BlowFamily a b R y D (fun i => p.weighted σ (e.F i)))
    (hψ : Tendsto ψ atTop atTop) (hz : Tendsto z atTop leftward)
    (hi : Tendsto (fun i => (z i).im) atTop (𝓝 t)) (ht : t ∈ Ioo (0:ℝ) π) :
    (∀ᶠ i in atTop, p.back (z i) ∈ Strip.openStrip) ∧
      Tendsto (fun i => p.weighted σ (e.F (ψ i)) (z i)) atTop (𝓝 0) ∧
      Tendsto (fun i => p.weighted σ (e.G (ψ i)) (z i)) atTop (𝓝 0) := by
  obtain ⟨a,b,ha,hb,hw,hta⟩ := band_around ht hd
  obtain ⟨R,y,hreg,hfam⟩ := hblow a b ha hb hw
  have him := hi.eventually (Ioo_mem_nhds hta.1 hta.2)
  have hs : ∀ᶠ i in atTop, p.back (z i) ∈ Strip.openStrip := by
    filter_upwards [hz.eventually (p.back_strip ha hb),him] with i h₁ h₂ using h₁ h₂
  have hf := (hfam.subseq hψ).escape (re_leftward.comp hz) hi hta
  refine ⟨hs,hf,?_⟩
  have hdisk : ∀ᶠ i in atTop, p.chart (z i) ∈ disk := by
    filter_upwards [him,(re_leftward.comp hz).eventually (eventually_lt_atBot R)]
      with i h₁ h₂ using (hreg _ ⟨h₁,h₂⟩).1
  have hg : Tendsto (fun i => window T (ν-2) (p.chart (z i)) *
      ‖e.F (ψ i) (p.chart (z i)) - e.G (ψ i) (p.chart (z i))‖) atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    filter_upwards [hdisk,hψ.eventually (Metric.tendstoUniformlyOn_iff.mp e.gap ε hε)]
      with i hi' h
    rw [dist_comm]
    exact h _ hi'
  have hq : 0 < ν-2 := by linarith [e.exponent]
  obtain ⟨C,hC,hc⟩ := p.multiplier_upper ha hb hq hσ
  have hgap : Tendsto (fun i => p.weighted σ (e.F (ψ i)) (z i) -
      p.weighted σ (e.G (ψ i)) (z i)) atTop (𝓝 0) := by
    have hu := hg.const_mul C
    rw [mul_zero] at hu
    refine squeeze_zero_norm' ?_ hu
    filter_upwards [hz.eventually hc,him] with i h₁ h₂
    rw [weighted,weighted,← mul_sub,norm_mul,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (h₁ h₂) (norm_nonneg _)
  simpa only [sub_sub_cancel,sub_zero] using hf.sub hgap

end TetrationEnergy.Single.Rate.EndParam

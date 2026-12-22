import TetrationEnergy.Single.Rate.Rescale.BlowChart
import TetrationEnergy.Single.Rate.Rescale.Blow
import TetrationEnergy.Single.Montel.MontelJoin

/-!
# End series of a limit field

The rescaled fields form a normal family. Convergence on the disk determines
their limit pointwise in the end chart. Its descent has zero constant term,
so the divided difference at zero represents the unweighted velocity.
-/

set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Rate
open Set Filter Topology Metric
open Complex (I)
open scoped Real

variable {a b R y : ℝ} {D σ : ℂ} {F : ℕ → ℂ → ℂ} {f g : ℂ → ℂ}

theorem BlowFamily.localNormal (h : BlowFamily a b R y D F) :
    LocalNormal atTop F (halfBand a b R) := by
  obtain ⟨C,_,hb⟩ := h.bound
  intro z hz
  obtain ⟨r,hr,hr'⟩ := Metric.mem_nhds_iff.mp ((halfBand_open a b R).mem_nhds hz)
  exact ⟨r,C,hr,hr',Eventually.of_forall fun i =>
    ⟨(h.analytic i).differentiableOn.mono hr',fun w hw => hb i w (hr' hw)⟩⟩

namespace EndParam
variable {T : ℝ} {X Y : ℂ → ℂ}

variable (p : EndParam T D X Y)

/-- Pointwise convergence on the disk determines the locally uniform weighted limit. -/
theorem weighted_limit (hp : p.RegularBand a b R)
    (h : BlowFamily a b R y D (fun i => p.weighted σ (F i)))
    (ht : ∀ w ∈ disk, Tendsto (fun i => F i w) atTop (𝓝 (f w))) :
    TendstoLocallyUniformlyOn (fun i => p.weighted σ (F i)) (p.weighted σ f)
      atTop (halfBand a b R) := by
  apply h.localNormal.locally_uniform
  intro z hz
  exact (ht _ (hp _ hz).1).const_mul (p.multiplier σ z)

/-- The velocity series is valid on the original band. -/
theorem velocity_of_blow (hp : p.RegularBand a b R)
    (hs : σ * D = 2 * (π:ℂ) * I) (he : 0 < σ.re)
    (h : BlowFamily a b R y D (fun i => p.weighted σ (F i)))
    (ht : ∀ w ∈ disk, Tendsto (fun i => F i w) atTop (𝓝 (f w))) :
    ∃ u : ℂ → ℂ, AnalyticAt ℂ u 0 ∧
      ∀ z ∈ halfBand a b R, p.velocity f z = u (Complex.exp (σ*z)) := by
  obtain ⟨u,hu,hu₀,hz⟩ := h.limit_descends hs he (p.weighted_limit hp h ht)
  refine ⟨dslope u 0,Corner.analyticAt_dslope hu,fun z hmem => ?_⟩
  apply mul_left_cancel₀ (Complex.exp_ne_zero (σ*z))
  have hd := sub_smul_dslope u 0 (Complex.exp (σ*z))
  rw [hu₀,sub_zero,sub_zero,smul_eq_mul] at hd
  rw [← p.weighted_eq,hz z hmem,hd]

theorem series_of_blow (hp : p.RegularBand a b R) (ha : 0 < a) (hb : b < π)
    (hs : σ * D = 2 * (π:ℂ) * I) (he : 1 < σ.re)
    (h : BlowFamily a b R y D (fun i => p.weighted σ (F i)))
    (ht : TendstoLocallyUniformlyOn F f atTop disk) : p.Series σ f := by
  obtain ⟨u,hu,hz⟩ := p.velocity_of_blow hp hs (zero_lt_one.trans he) h
    (fun _ hw => ht.tendsto_at hw)
  exact ⟨u,a,b,R,hu,ha,hb,by linarith [h.period,h.width],hz⟩

theorem series_of_blow_subseq (hp : p.RegularBand a b R) (ha : 0 < a) (hb : b < π)
    (hs : σ * D = 2 * (π:ℂ) * I) (he : 1 < σ.re)
    (h : BlowFamily a b R y D (fun i => p.weighted σ (F i)))
    {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    (ht : TendstoLocallyUniformlyOn (fun i => F (φ i)) f atTop disk) : p.Series σ f :=
  p.series_of_blow hp ha hb hs he (h.subseq hφ) ht

end EndParam
end TetrationEnergy.Single.Rate

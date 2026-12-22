import TetrationEnergy.Single.Kneser.KneserRigid
import TetrationEnergy.Single.Kneser.KneserChange
import TetrationEnergy.Single.Orbit.OrbitCollar

/-! Uniqueness for the original fundamental domain. Competitors need
only be holomorphic through the two edges, have the prescribed jump
and be injective modulo the period on the half-open domain. -/
noncomputable section
namespace TetrationEnergy.Single.Orbit
open Set Filter Topology Complex Fixed
open scoped Real

variable {L : ℝ} {ψ D q : ℂ → ℂ} {z : ℂ}

theorem identity_on_real {f g : ℂ → ℂ} {t : ℝ} (hf : AnalyticAt ℂ f (t:ℂ))
    (hg : AnalyticAt ℂ g (t:ℂ)) (he : ∀ s : ℝ, f s = g s) :
    f =ᶠ[𝓝 (t:ℂ)] g := by
  refine (hf.frequently_eq_iff_eventually_eq hg).mp ?_
  have ht : Tendsto (fun s : ℝ => (s:ℂ)) (𝓝[≠] t) (𝓝[≠] (t:ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨continuous_ofReal.continuousWithinAt,?_⟩
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact fun hn => hs (ofReal_injective hn)
  intro hn
  obtain ⟨s,hs⟩ := (ht.eventually hn).exists
  exact hs (he s)

theorem analytic_seam (h : Certificate L) (hq : AnalyticOnNhd ℂ q (core L))
    (hs : ∀ t : ℝ, q (advance L t) = q t + period) (t : ℝ) :
    ∀ᶠ w in 𝓝 (t:ℂ), q (advance L w) = q w + period := by
  have ht := half_core L (real_half h t)
  have ha : AnalyticAt ℂ (advance L) (t:ℂ) :=
    (h.G_analytic (zone_chart (core_zone h ht))).add analyticAt_const
  exact identity_on_real (f := q ∘ advance L) (g := fun z => q z + period)
    ((hq _ (real_advanced h t)).comp ha) ((hq _ ht).add analyticAt_const) hs

theorem analytic_low (h : Certificate L) (hq : AnalyticOnNhd ℂ q (core L))
    (hs : ∀ t : ℝ, q (advance L t) = q t + period)
    {z : ℂ} (hz : z ∈ half L) : low L q =ᶠ[𝓝 z] q := by
  rcases hz.1.eq_or_lt with he|hi
  · have hr : z = (z.re:ℂ) := by apply Complex.ext <;> simp [← he]
    rw [hr]
    let t := z.re
    have ht := real_half h t
    have hd := advance_deriv h (basin_zone h (half_basin _ ht))
    have ha : 0 < (advance L t).im := by simpa [advance_real h] using h.root.angle.1
    filter_upwards [(basin_open L).eventually_mem (half_basin L ht),
      (continuous_im.continuousAt.comp hd.hasDerivAt.continuousAt).eventually
        (lt_mem_nhds ha),analytic_seam h hq hs t] with w hw hv hh
    rcases le_or_gt 0 w.im with hp|hn
    · exact low_self h q ⟨hp,hw.1⟩
    · have hm : advance L w ∈ half L := ⟨le_of_lt hv,advance_below h (basin_zone h hw) hn⟩
      rw [low_step h q hw hn,low_self h q hm,hh,add_sub_cancel_right]
  · have hm : z ∈ Warp.flat 0 (θ L) := ⟨hi,hz.2⟩
    filter_upwards [(Warp.flat_open _ _).eventually_mem hm] with w hw
    exact low_self h q ⟨hw.1.le,hw.2⟩

theorem Sewing.unique_shift (p : Sewing L ψ D) (h : Certificate L)
    (hq : AnalyticOnNhd ℂ q (core L))
    (hs : ∀ t : ℝ, q (advance L t) = q t + period)
    (hi : InjOn (exp ∘ q) (half L)) : ∃ a : ℂ, ∀ z ∈ core L, q z = a + ψ z := by
  have hd (z) (hz : z ∈ half L) : DifferentiableAt ℂ (low L q) z :=
    (hq _ (half_core L hz)).differentiableAt.congr_of_eventuallyEq (analytic_low h hq hs hz)
  obtain ⟨F,hF,hj,hp,he⟩ := p.change_entire h hd hi
  have hh {z} (hz : z ∈ half L) : q z = F 0 + ψ z :=
    (he _ hz).symm.trans (entire_shift hF hj hp _)
  refine ⟨F 0,fun z hz => ?_⟩
  rcases core_decompose h hz with hv|⟨t,rfl⟩
  · exact hh hv
  · rw [hs,hh (real_half h t),p.seam,period,add_assoc]

end TetrationEnergy.Single.Orbit

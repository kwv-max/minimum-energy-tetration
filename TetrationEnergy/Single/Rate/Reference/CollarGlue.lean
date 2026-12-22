import TetrationEnergy.Single.Rate.Reference.CollarCorner

/-! Continue the given strip function first at the left end, then
at the right by reflection. On every seam the two germs agree on a
real line segment, even at the top and bottom of the closed strip. -/

set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Rate.Collar
open Complex Set Filter Topology Metric Strip
open scoped Real ComplexConjugate

variable {T r R : ℝ} {S U F G : ℂ → ℂ} {z : ℂ}

theorem closed_germ (hz : z ∈ closedStrip) (hf : AnalyticAt ℂ F z)
    (hg : AnalyticAt ℂ G z) (he : ∀ᶠ w in 𝓝 z, w ∈ closedStrip → F w = G w) :
    F =ᶠ[𝓝 z] G := by
  apply (hf.frequently_eq_iff_eventually_eq hg).mp
  have ht : Tendsto (fun t : ℝ => z+(t:ℂ)) (𝓝[≠] 0) (𝓝[≠] z) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa using (continuous_ofReal.continuousWithinAt
        (x := (0:ℝ)) (s := {(0:ℝ)}ᶜ)).tendsto.const_add z
    filter_upwards [self_mem_nhdsWithin] with t h
    exact fun hn => h (by simpa using (show z+(t:ℂ) = z from hn))
  intro hn
  obtain ⟨t,ht₁,ht₂⟩ := (ht.eventually (hn.and (he.filter_mono nhdsWithin_le_nhds))).exists
  exact ht₁ (ht₂ (by simpa only [closedStrip,mem_setOf_eq,add_im,ofReal_im,add_zero] using hz))

def reflected (F : ℂ → ℂ) (z : ℂ) : ℂ := conj (F (-conj z))

theorem reflected_analytic (hf : AnalyticAt ℂ F (-conj z)) :
    AnalyticAt ℂ (reflected F) z := by
  have hh : AnalyticAt ℂ (fun q => F (-q)) (conj z) :=
    hf.comp (f := fun q => -q) (by fun_prop)
  exact mirror_analytic hh

def patch (r : ℝ) (U F : ℂ → ℂ) (z : ℂ) := if z.re < r then U z else F z

def fold (F : ℂ → ℂ) (z : ℂ) := if z.re ≤ 0 then F z else reflected F z

theorem patch_eq (hr : r < R) (he : ∀ w ∈ closedStrip, w.re < R → U w = F w)
    (hz : z ∈ closedStrip) : patch r U F z = F z := by
  unfold patch
  split
  · exact he z hz (by linarith)
  rfl

theorem patch_analytic (hr : r < R) (hf : AnalyticOnNhd ℂ F closedStrip)
    (hu : AnalyticOnNhd ℂ U {w : ℂ | w.im ∈ Icc (-1) (π+1) ∧ w.re < R})
    (he : ∀ w ∈ closedStrip, w.re < R → U w = F w) :
    AnalyticOnNhd ℂ (patch r U F) closedStrip := by
  intro z hz
  apply (hf z hz).congr
  rcases lt_or_ge z.re R with ht|ht
  · have ha := hu z ⟨⟨by linarith only [hz.1],by linarith only [hz.2]⟩,ht⟩
    have hh := closed_germ hz (hf z hz) ha
      ((continuous_re.continuousAt.eventually (gt_mem_nhds ht)).mono fun w hw hb =>
        (he w hb hw).symm)
    filter_upwards [hh] with w hw
    unfold patch
    split
    · exact hw
    rfl
  filter_upwards [continuous_re.continuousAt.eventually (lt_mem_nhds (hr.trans_le ht))]
    with w hw
  exact (if_neg (not_lt.mpr (le_of_lt hw)) : patch r U F w = F w).symm

theorem fold_reflect (F : ℂ → ℂ) (hz : z.re ≠ 0) :
    fold F (-conj z) = conj (fold F z) := by
  rcases lt_or_gt_of_ne hz with h|h
  · simp only [fold,neg_re,conj_re,if_pos h.le,if_neg (not_le.mpr (neg_pos.mpr h)),
      reflected,map_neg,starRingEnd_self_apply,neg_neg]
  simp only [fold,neg_re,conj_re,if_neg (not_le.mpr h),if_pos (neg_nonpos.mpr h.le),
    reflected,starRingEnd_self_apply]

theorem fold_analytic (hf : AnalyticOnNhd ℂ F closedStrip)
    (he : ∀ z ∈ closedStrip, F (-conj z) = conj (F z)) :
    AnalyticOnNhd ℂ (fold F) closedStrip := by
  intro z hz
  have hz' : -conj z ∈ closedStrip := by simpa [closedStrip] using hz
  have hh := closed_germ hz (hf z hz) (reflected_analytic (hf _ hz'))
    (Eventually.of_forall fun w hw => by simp only [reflected,he w hw,starRingEnd_self_apply])
  apply (hf z hz).congr
  filter_upwards [hh] with w hw
  unfold fold
  split
  · rfl
  exact hw

end TetrationEnergy.Single.Rate.Collar

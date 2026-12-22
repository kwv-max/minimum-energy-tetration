import TetrationEnergy.Single.Slit.TowerInverse
import TetrationEnergy.Single.Slit.TowerEnds

/-! Uniqueness on the slit domain and the lower-end estimate. -/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Slit
open Set Filter Topology Complex Fixed Orbit
open scoped Real ComplexConjugate

variable {L : ℝ} {A : ℂ → ℂ} {z x : ℂ} {n : ℤ}


theorem zero_mem : (0:ℂ) ∈ domain := Or.inl (by norm_num)

theorem star_domain : StarConvex ℝ 0 domain := by
  intro y hy a b ha hb he
  rw [smul_zero,zero_add]
  rcases hb.eq_or_lt with rfl|hb'
  · rw [zero_smul]; exact zero_mem
  rcases hy with h|h
  · exact Or.inl (by rw [smul_re,smul_eq_mul]; nlinarith)
  · exact Or.inr (by rw [smul_im,smul_eq_mul]; exact mul_ne_zero hb'.ne' h)

theorem inverse_unique (q : IsKneserAbel L A) (h : Certificate L)
    {F G : ℂ → ℂ} (hf : AnalyticOnNhd ℂ F domain) (hg : AnalyticOnNhd ℂ G domain)
    (he : ∀ x ∈ fundamental L, F (A x) = G (A x)) : EqOn F G domain := by
  have hu : ∀ᶠ x in 𝓝 (1:ℂ), x ∈ fundamental L := by
    have ht : m L < (1:ℂ).re := h.m_range.2
    have hn : ‖(1:ℂ)‖ < ‖P L‖ := by rw [norm_one]; exact radius_gt h
    filter_upwards [continuous_re.continuousAt.eventually (lt_mem_nhds ht),
      continuousAt_id.norm.eventually (gt_mem_nhds hn)] with y hy hy'
    exact half_fundamental h ((half_condition h).mpr ⟨hy.le,hy'⟩)
  have ht : Tendsto A (𝓝[≠] (1:ℂ)) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa only [q.normalized] using (q.analytic _ (one_fundamental h)).continuousAt
        |>.continuousWithinAt.tendsto (s := {(1:ℂ)}ᶜ)
    filter_upwards [self_mem_nhdsWithin,hu.filter_mono nhdsWithin_le_nhds] with x hx hm
    exact fun e => hx (q.injective h hm (one_fundamental h) (e.trans q.normalized.symm))
  apply hf.eqOn_of_preconnected_of_frequently_eq hg (star_domain.isPathConnected zero_mem).isConnected.isPreconnected zero_mem
  apply ht.frequently
  exact ((hu.mono he).filter_mono nhdsWithin_le_nhds).frequently

theorem tower_lower (q : IsKneserAbel L A) (hl : L = Real.log 2 ∨ L = 1) (B : ℝ) :
    Tendsto (tower L A) (comap Complex.im atBot ⊓ 𝓟 {z : ℂ | |z.re| ≤ B})
      (𝓝 (conj (P L))) := by
  let b := comap Complex.im atBot ⊓ 𝓟 {z : ℂ | |z.re| ≤ B}
  have hi : Tendsto Complex.im b atBot := tendsto_comap.mono_left inf_le_left
  have ht : Tendsto (conj : ℂ → ℂ) b
      (comap Complex.im atTop ⊓ 𝓟 {z : ℂ | |z.re| ≤ B}) := by
    refine tendsto_inf.mpr ⟨tendsto_comap_iff.mpr ?_,tendsto_principal.mpr ?_⟩
    · exact tendsto_neg_atBot_atTop.comp hi
    exact eventually_inf_principal.mpr (Eventually.of_forall fun z hz => hz)
  have ht' := (tower_upper q (certificate_of_base hl) B).comp ht
  apply (continuous_conj.continuousAt.tendsto.comp ht').congr'
  filter_upwards [hi.eventually (eventually_lt_atBot 0)] with z hz
  exact (congrArg conj (tower_reflect q hl (show z ∈ domain from
    Or.inr hz.ne))).trans (conj_conj _)

end TetrationEnergy.Single.Slit

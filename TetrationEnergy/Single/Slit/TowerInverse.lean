import TetrationEnergy.Single.Slit.Tower
import TetrationEnergy.Single.FlowLimit

/-! On the closed lens, inversion is exact. On the full real interval
of existence, the holomorphic function equals the height solution. -/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Slit
open Set Filter Topology Complex Fixed Orbit
open scoped Real ComplexConjugate

variable {L : ℝ} {A : ℂ → ℂ} {z x : ℂ} {n : ℤ}

open Warp

theorem connected_lens (h : Certificate L) : IsPreconnected (fundamental L) := by
  have hc : Convex ℝ (core L) :=
    (convex_halfSpace_ge Complex.imLm.isLinear 0).inter
      (convex_halfSpace_le Complex.imLm.isLinear (θ L))
  rw [← lens_eq_fundamental h]
  exact hc.isPreconnected.image (J₀ L) (fun z hz =>
    (Maps.J_analytic L (zone_chart (core_zone h hz)).ne).continuousAt.continuousWithinAt)

theorem inverse_domain (q : IsKneserAbel L A) (hl : L = Real.log 2 ∨ L = 1)
    (hx : x ∈ fundamental L) : A x ∈ domain := by
  by_cases hi : (A x).im = 0
  · have h := certificate_of_base hl
    have he := q.injective h (conj_fundamental hx) hx
      ((q.reflect h hx).trans (conj_eq_iff_im.mpr hi))
    have h₀ := conj_eq_iff_re.mp he
    have ht := (q.univalent h).real_bounds hl x.re
      ((fundamental_real h).mp (h₀.symm ▸ hx))
    rw [h₀] at ht
    exact Or.inl (by linarith [ht.1])
  exact Or.inr hi

theorem tower_inverse (q : IsKneserAbel L A) (hl : L = Real.log 2 ∨ L = 1) :
    LeftInvOn (tower L A) A (fundamental L) := by
  have h := certificate_of_base hl
  have ha : AnalyticOnNhd ℂ (tower L A ∘ A) (fundamental L) :=
    fun _ hx => (tower_regular q hl (inverse_domain q hl hx)).1.comp (q.analytic _ hx)
  have hh : tower L A ∘ A =ᶠ[𝓝 (1:ℂ)] id := by
    have h₁ : (1:ℂ) ∈ lensHalf L := by
      simpa using real_mem_lensHalf h (right_mem_Icc.mpr h.m_range.2.le)
    simpa only [Function.comp_def,Int.cast_zero,add_zero,zero_iterate,id_def]
      using! translate_germ q h h₁ 0
  exact ha.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_id (connected_lens h)
    (one_fundamental h) hh

theorem tower_real (q : IsKneserAbel L A) (hl : L = Real.log 2 ∨ L = 1)
    {t : ℝ} (ht : -2 < t) :
    tower L A t = (heightExtension L (kneserInverse L) t : ℂ) := by
  have h := certificate_of_base hl
  have hv := q.univalent h
  let f (t : ℝ) := (tower L A t).re
  have ha : AnalyticOnNhd ℝ f (Ioi (-2)) :=
    fun _ hx => (tower_regular q hl (real_mem.mpr hx)).1.re_ofReal
  have h₀ := (kneser_spec hl).data hl
  have h₁ : Tendsto (kneser L) (𝓝[<] 1) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa only [h₀.2.1] using ((kneser_spec hl).analytic 1
        (right_mem_Icc.mpr zero_le_one)).continuousAt.continuousWithinAt.tendsto (s := Iio 1)
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (lt_mem_nhds (zero_lt_one : (0:ℝ)<1))] with x hx hx'
    exact fun he => (show x < 1 from hx).ne
      (((kneser_spec hl).bijective hl).injOn ⟨hx'.le,(show x < 1 from hx).le⟩
        (right_mem_Icc.mpr zero_le_one) (he.trans h₀.2.1.symm))
  have h₂ : ∃ᶠ y in 𝓝[≠] (0:ℝ), f y = heightExtension L (kneserInverse L) y := by
    apply h₁.frequently
    apply Eventually.frequently
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (lt_mem_nhds h.m_range.2)] with x hx hx'
    have hm : x ∈ Icc (m L) 1 := ⟨hx'.le,(show x < 1 from hx).le⟩
    have hu : x ∈ Icc (0:ℝ) 1 := ⟨h.m_range.1.le.trans hm.1,hm.2⟩
    have he := hv.real_value h (show x ∈ Icc (m L) ‖P L‖ from
      ⟨hm.1,hm.2.trans (radius_gt h).le⟩)
    rw [hv.abel_real_eq hl hu] at he
    change (tower L A (kneser L x)).re = heightExtension L (kneserInverse L) (kneser L x)
    rw [kneser_height_left hl hu,←he,tower_inverse_half q (real_mem_lensHalf h hm),ofReal_re]
  have hu := ha.eqOn_of_preconnected_of_frequently_eq (kneser_height_analytic hl)
    isPreconnected_Ioi (show (0:ℝ) ∈ Ioi (-2) by norm_num) h₂
  rw [← hu (show t ∈ Ioi (-2) from ht)]
  exact (conj_eq_iff_re.mp ((tower_reflect q hl (real_mem.mpr ht)).symm.trans
    (congrArg _ (conj_ofReal t)))).symm

end TetrationEnergy.Single.Slit

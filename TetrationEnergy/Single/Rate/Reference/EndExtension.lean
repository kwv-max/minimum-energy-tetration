import TetrationEnergy.Single.Rate.Reference.EndRemainder

/-! Propagation through the arcs by the identity theorem. -/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Rate.EndParam
open Set Filter Topology Metric Real
open Complex (I)
variable {T : ℝ} {D : ℂ} {X Y : ℂ → ℂ} (p : EndParam T D X Y)

variable {σ : ℂ} {g S : ℂ → ℂ}

theorem Series.expansion {p : EndParam T D X Y} (h : p.Series σ S)
    (he : 0 < σ.re) (ha : AnalyticOnNhd ℂ S (away T)) :
    EndExpansion T (σ.re+1) S := by
  obtain ⟨g,a,b,r,hg,hl,hr,hab,hf⟩ := h
  obtain ⟨C,hC,hb⟩ := p.remainder he hg
  obtain ⟨R,hR⟩ := cut_left ((p.extended_an he hg).and hb)
  refine ⟨p.initial g,p.extended σ g,R,C,p.initial_an g,p.initial_zero g,hC,
    fun z hz => (hR _ hz.2).1 hz.1,?_,fun z hz hz' => (hR _ hz').2 hz⟩
  let U : Set ℂ := {z | z ∈ Strip.closedStrip ∧ z.re < R}
  have hu : Convex ℝ U :=
    ((convex_halfSpace_ge Complex.imLm.isLinear 0).inter (convex_halfSpace_le Complex.imLm.isLinear π)).inter
      (convex_halfSpace_lt Complex.reLm.isLinear R)
  have h₁ : AnalyticOnNhd ℂ (p.extended σ g) U := fun z hz =>
    (hR _ hz.2).1 ⟨by linarith [hz.1.1],by linarith [hz.1.2]⟩
  have h₂ : AnalyticOnNhd ℂ (S ∘ Strip.chi T) U := fun z hz =>
    (ha _ (Strip.chi_mem_away p.angle hz.1)).comp (Strip.chi_analytic p.angle hz.1)
  obtain ⟨a',ha',ha⟩ := exists_between hab
  obtain ⟨b',hb',hb⟩ := exists_between ha
  obtain ⟨c,hc,hc'⟩ := exists_between hb'
  obtain ⟨r',hr'⟩ := p.extended_core ha' hb hf
  let z₀ : ℂ := ⟨min R r'-1,c⟩
  have hz₀ : z₀ ∈ U :=
    ⟨⟨le_of_lt (lt_trans (hl.trans ha') hc),le_of_lt (lt_trans (hc'.trans hb) hr)⟩,
      lt_of_lt_of_le (sub_lt_self _ one_pos) (min_le_left R r')⟩
  have hz : z₀ ∈ halfBand a' b' r' :=
    ⟨⟨hc,hc'⟩,lt_of_lt_of_le (sub_lt_self _ one_pos) (min_le_right R r')⟩
  have heq := h₁.eqOn_of_preconnected_of_eventuallyEq h₂ hu.isPreconnected hz₀
    (hr'.eventuallyEq_of_mem ((halfBand_open _ _ _).mem_nhds hz))
  exact fun z hz hz' => heq (show z ∈ U from ⟨hz,hz'⟩)

end TetrationEnergy.Single.Rate.EndParam

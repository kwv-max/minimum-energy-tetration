import TetrationEnergy.Single.Height.HeightsBase

/-! Uniform convergence on compact sets of heights. On any one compact
set only finitely many exponentials are needed. The backwards logarithm
is used on a subinterval of heights bounded away from −1 after translation. -/

set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single
open Set Filter Topology Welding

variable {ι : Type*} {p : Filter ι} {F : ι → ℝ → ℝ} {t : ℝ → ℝ} {K : Set ℝ}

/-- Continuity on the limit image suffices to pass to the composite on a
compact interval. In particular no quantitative bound at height −2 is needed. -/
theorem height_compose_uniform (hK : IsCompact K) (ht : TendstoUniformlyOn F t p K)
    (hc : ContinuousOn t K) (g : ℝ → ℝ) (hg : ∀ x ∈ K, ContinuousAt g (t x)) :
    TendstoUniformlyOn (fun i x => g (F i x)) (fun x => g (t x)) p K := by
  rw [← tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hK,
    tendstoLocallyUniformlyOn_iff_forall_tendsto]
  intro x hx
  have h₁ : Tendsto (fun z : ι × ℝ => t z.2) (p ×ˢ 𝓝[K] x) (𝓝 (t x)) :=
    (hc x hx).tendsto.comp tendsto_snd
  have h₂ : Tendsto (fun z : ι × ℝ => F z.1 z.2) (p ×ˢ 𝓝[K] x) (𝓝 (t x)) :=
    h₁.congr_uniformity
      ((tendstoLocallyUniformlyOn_iff_forall_tendsto.mp ht.tendstoLocallyUniformlyOn) x hx)
  exact (((hg x hx).tendsto.comp h₁).prodMk_nhds
    ((hg x hx).tendsto.comp h₂)).mono_right (nhds_le_uniformity _)

/-- A compact height set is controlled by finitely many forward iterates
and one logarithm evaluated on a compact subinterval of (−1,0]. -/
theorem heightExtension_uniform (L : ℝ) (hc : ContinuousOn t (Icc (-1) 0))
    (hp : ∀ h ∈ Ioc (-1:ℝ) 0, 0 < t h) (ht : TendstoUniformlyOn F t p (Icc (-1) 0))
    (hK : IsCompact K) (hs : K ⊆ Ioi (-2)) :
    TendstoUniformlyOn (fun i => heightExtension L (F i)) (heightExtension L t) p K := by
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  rcases K.eq_empty_or_nonempty with h | hn
  · simp [h]
  obtain ⟨m,hm,hmin⟩ := hK.exists_isMinOn hn continuous_id.continuousOn
  obtain ⟨M,hM⟩ := hK.bddAbove
  let a := min (m+1) 0
  have ha : -1 < a := lt_min (by linarith only [show -2 < m from hs hm]) (by norm_num)
  have ha' : Icc a 0 ⊆ Icc (-1:ℝ) 0 := Icc_subset_Icc_left ha.le
  have hleft := height_compose_uniform isCompact_Icc (ht.mono ha') (hc.mono ha')
    (fun y => Real.log y / L)
    (fun y hy => (Real.continuousAt_log (hp y ⟨ha.trans_le hy.1,hy.2⟩).ne').div_const L)
  let g := fun y : ℝ => Real.exp (L*y)
  have hg : Continuous g := by unfold g; fun_prop
  have hright : ∀ᶠ i in p, ∀ n ∈ Finset.range (⌈M⌉₊+1), ∀ y ∈ Icc (-1:ℝ) 0,
      dist (g^[n] (t y)) (g^[n] (F i y)) < ε := by
    apply (eventually_all_finset _).mpr
    intro n _
    exact Metric.tendstoUniformlyOn_iff.mp
      (height_compose_uniform isCompact_Icc ht hc g^[n] (fun _ _ => (hg.iterate n).continuousAt))
      ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hleft ε hε,hright] with i hi hi'
  intro x hx
  by_cases h : x < -1
  · rw [heightExtension,if_pos h,heightExtension,if_pos h]
    have hm' : m ≤ x := hmin hx
    exact hi (x+1) ⟨(min_le_left _ _).trans (by linarith only [hm']),by linarith only [h]⟩
  · rw [heightExtension,if_neg h,heightExtension,if_neg h]
    have hm' := height_cell (not_lt.mp h)
    exact hi' ⌈x⌉₊ (Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.ceil_mono (hM hx))))
      (x - (⌈x⌉₊:ℝ)) ⟨by linarith only [hm'.1],sub_nonpos.mpr hm'.2⟩

theorem heightExtension_locallyUniform (L : ℝ) (hc : ContinuousOn t (Icc (-1) 0))
    (hp : ∀ h ∈ Ioc (-1:ℝ) 0, 0 < t h) (ht : TendstoUniformlyOn F t p (Icc (-1) 0)) :
    TendstoLocallyUniformlyOn (fun i => heightExtension L (F i)) (heightExtension L t) p
      (Ioi (-2)) :=
  (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_Ioi).mpr
    (fun _ hs hK => heightExtension_uniform L hc hp ht hK hs)

end TetrationEnergy.Single


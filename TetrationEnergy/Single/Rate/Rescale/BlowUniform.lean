import TetrationEnergy.Single.Rate.Rescale.BlowEscape

/-!
# Uniform control of the left end

The moving-point assertion gives a common cutoff in the real coordinate
and in the sequence index. Thus local uniform convergence automatically
extends to every smaller closed half strip, including its unbounded end.
-/

set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Rate.BlowFamily
open Set Filter Topology Complex

variable {a b R y : ℝ} {D : ℂ} {E : ℕ → ℂ → ℂ} {f : ℂ → ℂ} {K : Set ℝ}

theorem escape_uniform (h : BlowFamily a b R y D E) (hc : IsCompact K) (hk : K ⊆ Ioo a b)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ r : ℝ, r < R ∧ ∃ N : ℕ, ∀ i ≥ N, ∀ z : ℂ, z.im ∈ K → z.re < r → ‖E i z‖ < ε := by
  by_contra! hn
  choose φ hφ z hK hz he using fun n : ℕ => hn (R - n - 1)
    (by linarith [Nat.cast_nonneg (α := ℝ) n]) n
  have hr : Tendsto (fun n => (z n).re) atTop atBot := by
    apply tendsto_atBot.mpr
    intro c
    filter_upwards [tendsto_natCast_atTop_atTop.eventually
      (eventually_ge_atTop (R-c))] with n hnc
    linarith only [hnc,hz n]
  have ht := (h.subseq (tendsto_atTop_mono hφ tendsto_id)).escape_of_compact hr hc hk
    (Eventually.of_forall hK)
  obtain ⟨i,hi⟩ := (Metric.tendsto_nhds.mp ht ε hε).exists
  exact (he i).not_gt (by simpa only [dist_zero_right] using hi)

theorem limit_uniform (h : BlowFamily a b R y D E)
    (ht : TendstoLocallyUniformlyOn E f atTop (halfBand a b R))
    (hc : IsCompact K) (hk : K ⊆ Ioo a b) {x : ℝ} (hx : x < R) :
    TendstoUniformlyOn E f atTop (Iic x ×ℂ K) := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  obtain ⟨r,hr,N,hn⟩ := h.escape_uniform hc hk (by positivity : 0 < ε/3)
  have hsub : Icc r x ×ℂ K ⊆ halfBand a b R :=
    fun _ hz => ⟨hk hz.2,hz.1.2.trans_lt hx⟩
  have hu := (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact
    (isCompact_Icc.reProdIm hc)).mp (ht.mono hsub)
  filter_upwards [eventually_ge_atTop N,Metric.tendstoUniformlyOn_iff.mp hu ε hε]
    with i hi hi' z hz
  rcases lt_or_ge z.re r with hzr|hzr
  · have hm : z ∈ halfBand a b R := ⟨hk hz.2,hzr.trans hr⟩
    have hb : ‖f z‖ ≤ ε/3 := le_of_tendsto (ht.tendsto_at hm).norm
      ((eventually_ge_atTop N).mono fun j hj => (hn j hj z hz.2 hzr).le)
    rw [dist_eq_norm]
    exact (norm_sub_le _ _).trans_lt (by linarith [hn i hi z hz.2 hzr])
  · exact hi' z ⟨⟨hzr,hz.1⟩,hz.2⟩

end TetrationEnergy.Single.Rate.BlowFamily

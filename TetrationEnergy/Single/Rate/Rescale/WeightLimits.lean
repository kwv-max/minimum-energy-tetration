import TetrationEnergy.Single.Rate.Rescale.WeightNormalize

/-! Consequences of weighted bounds on compact subsets and on moving
evaluation points. The window itself vanishes even at a corner. -/

set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Rate
open Set Metric Filter Topology Real

variable {T p : ℝ} {w : ℂ}

theorem window_off_disk (T p : ℝ) (hw : w ∉ disk) : window T p w = 0 := by
  have hn : 1 ≤ ‖w‖ := le_of_not_gt (mt mem_ball_zero_iff.mpr hw)
  have hd : depth w ≤ 0 := sub_nonpos.mpr (one_le_pow₀ hn)
  rw [window, Real.sqrt_eq_zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg hd (norm_nonneg _)),
    mul_zero]

/-- Each corner distance dominates the radial gap. This estimate is
uniform even if the two prescribed corners approach each other. -/
theorem window_le_depth (T p : ℝ) (hw : w ∈ disk) :
    window T p w ≤ 2 * (depth w)^(p-1) := by
  have hd := depth_pos hw
  have hD := diskFactor_pos (not_corner_of_mem_ball T hw)
  have hb (t : ℝ) : depth w ≤ 2 * ‖w - circleMap 0 1 t‖ := by
    apply (depth_le_gap w).trans
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    have hh := (norm_sub_norm_le (circleMap 0 1 t) w).trans_eq (norm_sub_rev _ _)
    simpa only [norm_circleMap_zero, abs_one] using hh
  have hb' : (depth w)^2 ≤ 4 * ‖diskFactor T w‖ := by
    rw [diskFactor, norm_mul, pow_two]
    exact (mul_le_mul (hb T) (hb (-T)) hd.le (by positivity)).trans_eq (by ring)
  have he : √(depth w / ‖diskFactor T w‖) ≤ 2 / depth w := by
    rw [Real.sqrt_le_iff, div_pow, div_le_div_iff₀ hD (by positivity)]
    refine ⟨by positivity, ?_⟩
    nlinarith only [hb', mul_le_of_le_one_left (sq_nonneg (depth w)) (depth_le_one w)]
  rw [window, Real.rpow_sub_one hd.ne']
  exact (mul_le_mul_of_nonneg_left he (Real.rpow_nonneg hd.le p)).trans_eq (by ring)

theorem window_boundary (T : ℝ) (hp : 1 < p) (hw : ‖w‖ = 1) :
    Tendsto (window T p) (𝓝 w) (𝓝 0) := by
  have ht : Tendsto (fun z => 2 * |depth z|^(p-1)) (𝓝 w) (𝓝 0) := by
    have he : ContinuousAt (fun z => 2 * |depth z|^(p-1)) w :=
      continuousAt_const.mul (depth_continuous.abs.continuousAt.rpow_const
        (Or.inr (sub_nonneg.mpr hp.le)))
    simpa [depth, hw, Real.zero_rpow (sub_pos.mpr hp).ne'] using he.tendsto
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht ?_ ?_
  · intro z
    by_cases hz : z ∈ disk
    · exact (window_pos T p hz).le
    · exact (window_off_disk _ _ hz).ge
  · intro z
    by_cases hz : z ∈ disk
    · simp only [abs_of_pos (depth_pos hz)]
      exact window_le_depth _ _ hz
    · rw [window_off_disk _ _ hz]
      positivity

theorem window_inverse_bound (T p : ℝ) {K : Set ℂ} (hs : K ⊆ disk) (hk : IsCompact K) :
    ∃ A : ℝ, 0 < A ∧ ∀ z ∈ K, (window T p z)⁻¹ ≤ A := by
  have hc := ((window_continuous T p).mono hs).inv₀ (fun _ hz => (window_pos _ _ (hs hz)).ne')
  obtain ⟨M, hm⟩ := hk.exists_bound_of_continuousOn hc
  exact ⟨max M 1, lt_max_of_lt_right zero_lt_one, fun z hz =>
    ((le_abs_self _).trans (hm z hz)).trans (le_max_left _ _)⟩

namespace Escape
variable {L κ ν : ℝ} {X S : ℂ → ℂ} (e : Escape L κ T ν X S)

theorem gap_at {z : ℕ → ℂ} (hz : ∀ᶠ i in atTop, z i ∈ disk) :
    Tendsto (fun i => window T (ν-2) (z i) * ‖e.F i (z i) - e.G i (z i)‖)
      atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [hz, Metric.tendstoUniformlyOn_iff.mp e.gap ε hε] with i hi hb
  rw [dist_comm]
  exact hb _ hi

theorem large_second : ∀ᶠ i in atTop,
    1/4 ≤ window T (ν-2) (e.w i) * ‖e.G i (e.w i)‖ := by
  have ht := e.gap_at (Eventually.of_forall e.mem)
  filter_upwards [ht.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1/4))] with i hi
  have hh := mul_le_mul_of_nonneg_left (norm_sub_norm_le (e.F i (e.w i)) (e.G i (e.w i)))
    (window_pos T (ν-2) (e.mem i)).le
  rw [mul_sub] at hh
  linarith only [hh, hi, e.large i]

theorem gap_compact : TendstoLocallyUniformlyOn (e.F - e.G) 0 atTop disk := by
  apply (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball).mpr
  intro K hs hk
  obtain ⟨A, hA, ha⟩ := window_inverse_bound T (ν-2) hs hk
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp e.gap (ε/A) (div_pos hε hA)] with i hi z hz
  have h := hi z (hs hz)
  have hw := window_pos T (ν-2) (hs hz)
  rw [Pi.zero_apply, dist_zero_left, Real.norm_of_nonneg
    (mul_nonneg hw.le (norm_nonneg _)), lt_div_iff₀ hA] at h
  rw [Pi.zero_apply, dist_zero_left]
  refine lt_of_le_of_lt ?_ h
  rw [mul_comm _ A]
  exact (le_of_eq (inv_mul_cancel_left₀ hw.ne' _).symm).trans
    (mul_le_mul_of_nonneg_right (ha z hz) (mul_nonneg hw.le (norm_nonneg _)))

end Escape
end TetrationEnergy.Single.Rate

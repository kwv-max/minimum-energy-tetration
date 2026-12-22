import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.InnerProductSpace.Basic

/-!
The sharp disk bound in §4 of Welding.

For the evaluation at w, apply the Cauchy formula to
`(1 - conj w * z) * g(z)^2 / ((z - r • a) * (z - r • b))`.
The linear numerator cancels the norm of the Cauchy kernel on the circle.
Moving a and b outside by r > 1 decreases the boundary majorant, so we
can let r decrease to 1 in the *pointwise inequality* without exchanging
any integral and limit at a singular endpoint.
-/
noncomputable section
namespace TetrationEnergy.Single
open Set Filter Topology Metric MeasureTheory Real
open scoped ComplexConjugate RealInnerProductSpace

variable {T r B : ℝ} {w z : ℂ} {f g : ℂ → ℂ}

/-- The two corner factors in the trace density. -/
def diskFactor (T : ℝ) (z : ℂ) : ℂ :=
  (z - circleMap 0 1 T) * (z - circleMap 0 1 (-T))

/-- Squared form of the weighted Hardy space evaluation bound. -/
def DiskGrowth (T B : ℝ) (f : ℂ → ℂ) : Prop :=
  ∀ w ∈ ball (0 : ℂ) 1, (1 - ‖w‖^2) * ‖f w‖^2 ≤ B^2 * ‖diskFactor T w‖

theorem DiskGrowth.norm_le (h : DiskGrowth T B f) (hB : 0 ≤ B) (hw : w ∈ ball (0 : ℂ) 1) :
    ‖f w‖ ≤ B * √(‖diskFactor T w‖ / (1 - ‖w‖^2)) := by
  have hp : 0 < 1 - ‖w‖^2 :=
    sub_pos.mpr (pow_lt_one₀ (norm_nonneg _) (mem_ball_zero_iff.mp hw) (by decide))
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, Real.sq_sqrt (by positivity), ← mul_div_assoc, le_div_iff₀ hp, mul_comm]
  exact h w hw

theorem DiskGrowth.uniform_bound (h : DiskGrowth T B f) (hr : 0 < r) (hr' : r < 1)
    (hw : w ∈ ball (0 : ℂ) r) :
    ‖f w‖ ≤ √(B^2 * 4 / (1-r^2)) := by
  have hw' : w ∈ ball (0 : ℂ) 1 := ball_subset_ball hr'.le hw
  have hp : 0 < 1-r^2 := sub_pos.mpr (pow_lt_one₀ hr.le hr' (by decide))
  have ha (t : ℝ) : ‖w - circleMap 0 1 t‖ ≤ 2 := by
    apply (norm_sub_le _ _).trans
    simp only [norm_circleMap_zero, abs_one]
    linarith [mem_ball_zero_iff.mp hw']
  have hd : ‖diskFactor T w‖ ≤ 4 := by
    rw [diskFactor, norm_mul]
    exact (mul_le_mul (ha T) (ha (-T)) (norm_nonneg _) (by norm_num)).trans_eq (by norm_num)
  apply Real.le_sqrt_of_sq_le
  rw [le_div_iff₀ hp, mul_comm]
  exact (mul_le_mul_of_nonneg_right
    (sub_le_sub_left (pow_le_pow_left₀ (norm_nonneg w) (mem_ball_zero_iff.mp hw).le 2) _)
    (sq_nonneg _)).trans ((h w hw').trans (mul_le_mul_of_nonneg_left hd (sq_nonneg _)))

/-- The given boundary values need only agree almost everywhere with a continuous extension. -/
def DiskExtension (f : ℂ → ℂ) : Prop :=
  ∃ g, ContinuousOn g (closedBall (0 : ℂ) 1) ∧ EqOn g f (ball 0 1) ∧
    ∀ᵐ t : ℝ, g (circleMap 0 1 (-t)) = f (circleMap 0 1 (-t))

theorem ae_circleMap_avoid {s : Set ℂ} (hs : s.Countable) :
    ∀ᵐ t : ℝ, circleMap 0 1 (-t) ∉ s := by
  have ht : ((fun t : ℝ => -t) ⁻¹' (circleMap 0 1 ⁻¹' s)).Countable :=
    (hs.preimage_circleMap 0 one_ne_zero).preimage neg_injective
  exact measure_eq_zero_iff_ae_notMem.mp (ht.measure_zero volume)

theorem DiskExtension.of_countable {s : Set ℂ} (hs : s.Countable)
    (hc : ContinuousOn g (closedBall (0 : ℂ) 1)) (he : EqOn g f (ball 0 1))
    (hb : EqOn g f (sphere 0 1 \ s)) : DiskExtension f := by
  refine ⟨g, hc, he, ?_⟩
  filter_upwards [ae_circleMap_avoid hs] with t ht
  exact hb ⟨circleMap_mem_sphere 0 zero_le_one _, ht⟩

private def outerFactor (T r : ℝ) (z : ℂ) : ℂ :=
  (z - r • circleMap 0 1 T) * (z - r • circleMap 0 1 (-T))

private theorem outerFactor_ne (hr : 1 < r) (hz : z ∈ closedBall (0 : ℂ) 1) :
    outerFactor T r z ≠ 0 := by
  have hn (t : ℝ) : z - r • circleMap 0 1 t ≠ 0 := by
    apply sub_ne_zero.mpr
    intro he
    have h := mem_closedBall_zero_iff.mp hz
    rw [he, norm_smul, Real.norm_of_nonneg (zero_le_one.trans hr.le), norm_circleMap_zero,
      abs_one, mul_one] at h
    exact hr.not_ge h
  exact mul_ne_zero (hn T) (hn (-T))

private theorem outerFactor_ge (hr : 1 < r) (hz : ‖z‖ = 1) :
    ‖diskFactor T z‖ ≤ ‖outerFactor T r z‖ := by
  have h (a : ℂ) (ha : ‖a‖ = 1) : ‖z - a‖ ≤ ‖z - r • a‖ := by
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [norm_sub_sq_real, norm_sub_sq_real, real_inner_smul_right, norm_smul,
      Real.norm_of_nonneg (zero_le_one.trans hr.le), ha]
    have hi := real_inner_le_one_of_norm_eq_one hz ha
    nlinarith [mul_nonneg (sub_nonneg.mpr hr.le) (sub_nonneg.mpr hi), sq_nonneg (r-1)]
  rw [diskFactor, outerFactor, norm_mul, norm_mul]
  exact mul_le_mul (h _ (by simp)) (h _ (by simp)) (norm_nonneg _) (norm_nonneg _)

private theorem norm_kernel_cancel (hz : ‖z‖ = 1) (w : ℂ) :
    ‖1 - conj w * z‖ = ‖z - w‖ := by
  have he : (1 : ℂ) = conj z * z := by simp [Complex.conj_mul', hz]
  rw [he, ← sub_mul, ← map_sub, norm_mul, Complex.norm_conj, hz, mul_one]

/-- Cauchy estimate with a majorant in clockwise angular coordinates. -/
private theorem cauchy_majorant {p : ℝ → ℝ} (hg : DiffContOnCl ℂ g (ball 0 1))
    (hw : w ∈ ball (0 : ℂ) 1) (hi : IntervalIntegrable p volume 0 (2*π))
    (hm : ∀ᵐ t : ℝ, let z := circleMap 0 1 (-t); ‖z / (z-w) * g z‖ ≤ p t) :
    ‖g w‖ ≤ (2*π)⁻¹ * ∫ t in (0 : ℝ)..2*π, p t := by
  have hmean : circleAverage (fun z => z / (z-w) * g z) 0 1 = g w := by
    have hg' : DiffContOnCl ℂ g (ball 0 |(1 : ℝ)|) := by simpa
    simpa only [sub_zero, smul_eq_mul] using hg'.circleAverage_smul_div (by simpa using hw)
  rw [← hmean, ← circleAverage_zero_one_congr_inv, circleAverage_def, norm_smul,
    Real.norm_of_nonneg (by positivity)]
  simp_rw [circleMap_zero_inv, inv_one]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply (intervalIntegral.norm_integral_le_integral_norm (by positivity)).trans
  refine intervalIntegral.integral_mono_ae (by positivity) ?_ hi hm
  let Z : ℝ → ℂ := fun t => circleMap 0 1 (-t)
  have hZ : Continuous Z := (continuous_circleMap _ _).comp continuous_neg
  have hgZ : Continuous (fun t => g (Z t)) := hg.continuousOn_ball.comp_continuous hZ
    (fun _ => circleMap_mem_closedBall _ zero_le_one _)
  have hne : ∀ t, Z t - w ≠ 0 := fun _ => sub_ne_zero.mpr (circleMap_ne_mem_ball hw _)
  exact ((hZ.div (hZ.sub continuous_const) hne).mul hgZ).norm.intervalIntegrable _ _

private theorem shifted_disk_bound {p : ℝ → ℝ} (hg : DiffContOnCl ℂ g (ball 0 1))
    (hw : w ∈ ball (0 : ℂ) 1) (hi : IntervalIntegrable p volume 0 (2*π))
    (hm : ∀ᵐ t : ℝ, let z := circleMap 0 1 (-t); ‖g z‖^2 / ‖diskFactor T z‖ ≤ p t)
    (hr : 1 < r) :
    (1 - ‖w‖^2) * ‖g w‖^2 ≤ ((2*π)⁻¹ * ∫ t in (0 : ℝ)..2*π, p t) * ‖outerFactor T r w‖ := by
  let G := fun z => (1 - conj w * z) * g z ^ 2 / outerFactor T r z
  have hG : DiffContOnCl ℂ G (ball 0 1) := by
    refine DiffContOnCl.mk_ball ?_ ?_
    · refine DifferentiableOn.div (DifferentiableOn.mul ?_ (hg.1.pow 2)) ?_ ?_
      · fun_prop
      · unfold outerFactor
        fun_prop
      · exact fun z hz => outerFactor_ne hr (ball_subset_closedBall hz)
    · refine ContinuousOn.div (ContinuousOn.mul ?_ (hg.continuousOn_ball.pow 2)) ?_ ?_
      · fun_prop
      · unfold outerFactor
        fun_prop
      · exact fun z hz => outerFactor_ne hr hz
  have he : ‖G w‖ = (1 - ‖w‖^2) * ‖g w‖^2 / ‖outerFactor T r w‖ := by
    have hp := (pow_lt_one₀ (norm_nonneg _) (mem_ball_zero_iff.mp hw) (by decide : 2 ≠ 0))
    dsimp only [G]
    rw [norm_div, norm_mul, norm_pow, Complex.conj_mul', ← Complex.ofReal_pow,
      ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_of_nonneg (sub_nonneg.mpr hp.le)]
  rw [← div_le_iff₀ (norm_pos_iff.mpr (outerFactor_ne hr (ball_subset_closedBall hw))), ← he]
  apply cauchy_majorant hG hw hi
  filter_upwards [hm, ae_circleMap_avoid
    ((countable_singleton (circleMap 0 1 (-T))).insert (circleMap 0 1 T))] with t ht hne
  let z := circleMap 0 1 (-t)
  have hz : ‖z‖ = 1 := by simp [z]
  have hzw : ‖z-w‖ ≠ 0 := norm_ne_zero_iff.mpr
    (sub_ne_zero.mpr (circleMap_ne_mem_ball hw _))
  have hp : 0 < ‖diskFactor T z‖ := norm_pos_iff.mpr (mul_ne_zero
    (sub_ne_zero.mpr (fun h => hne (Or.inl h))) (sub_ne_zero.mpr (fun h => hne (Or.inr h))))
  change ‖z / (z-w) * ((1 - conj w * z) * g z ^ 2 / outerFactor T r z)‖ ≤ p t
  rw [norm_mul, norm_div, hz, norm_div, norm_mul, norm_pow, norm_kernel_cancel hz,
    ← mul_div_assoc, ← mul_assoc, one_div, inv_mul_cancel₀ hzw, one_mul]
  exact (div_le_div_of_nonneg_left (sq_nonneg _) hp (outerFactor_ge hr hz)).trans ht

/-- Weighted pointwise bound. Neither a square root branch nor radial convergence
of the singular quotient is needed. -/
theorem DiskExtension.growth {p : ℝ → ℝ} (he : DiskExtension f)
    (hf : DifferentiableOn ℂ f (ball 0 1)) (hi : IntervalIntegrable p volume 0 (2*π))
    (hm : ∀ᵐ t : ℝ, let z := circleMap 0 1 (-t); ‖f z‖^2 / ‖diskFactor T z‖ ≤ p t) :
    DiskGrowth T (√((2*π)⁻¹ * ∫ t in (0 : ℝ)..2*π, p t)) f := by
  obtain ⟨g, hc, hgf, hb⟩ := he
  have hg := DiffContOnCl.mk_ball (hf.congr (fun _ h => hgf h)) hc
  have hm' : ∀ᵐ t : ℝ, let z := circleMap 0 1 (-t); ‖g z‖^2 / ‖diskFactor T z‖ ≤ p t := by
    filter_upwards [hb, hm] with t ht h
    simpa only [ht] using h
  intro w hw
  rw [← hgf hw, Real.sq_sqrt']
  let A := (2*π)⁻¹ * ∫ t in (0 : ℝ)..2*π, p t
  have hc' : Continuous (fun r : ℝ => A * ‖outerFactor T r w‖) := by
    unfold outerFactor
    fun_prop
  have ht : Tendsto (fun r : ℝ => A * ‖outerFactor T r w‖) (𝓝[>] 1)
      (𝓝 (A * ‖diskFactor T w‖)) := by
    simpa only [outerFactor, diskFactor, one_smul] using
      (hc'.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Ioi 1))
  apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  apply ge_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact shifted_disk_bound hg hw hi hm' hr

end TetrationEnergy.Single

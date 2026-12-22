import TetrationEnergy.Single.Montel.MontelGrowth
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
The angular weight has two simple zeros. Its norm is
`|2 (cos t - cos T)|`, and the sine is nonzero at every zero of this
expression when 0 < T < π. Factoring out the angular distance gives
integrability for every power strictly greater than -1.
-/
noncomputable section
namespace TetrationEnergy.Single
open Set Filter Topology Metric MeasureTheory Real

variable {T a b p : ℝ} {z : ℂ}

def corners (T : ℝ) : Set ℂ := {circleMap 0 1 T, circleMap 0 1 (-T)}

theorem corners_countable (T : ℝ) : (corners T).Countable :=
  (countable_singleton _).insert _

theorem diskFactor_eq_zero : diskFactor T z = 0 ↔ z ∈ corners T := by
  simp [corners, diskFactor, mul_eq_zero, sub_eq_zero]

theorem not_corner_of_mem_ball (T : ℝ) (hz : z ∈ ball (0 : ℂ) 1) : z ∉ corners T := by
  rintro (rfl | h)
  · exact circleMap_notMem_ball _ _ _ hz
  · exact circleMap_ne_mem_ball hz (-T) h.symm

theorem norm_diskFactor_circleMap (T t : ℝ) :
    ‖diskFactor T (circleMap 0 1 (-t))‖ = ‖2 * (cos t - cos T)‖ := by
  have hs (x : ℝ) : circleMap 0 1 x + circleMap 0 1 (-x) = ((2 * cos x : ℝ) : ℂ) := by
    rw [← conj_circleMap_zero, Complex.add_conj, circleMap_zero_re, one_mul]
  have hm (x : ℝ) : circleMap 0 1 x * circleMap 0 1 (-x) = 1 := by
    rw [← conj_circleMap_zero, Complex.mul_conj']
    simp
  have he : diskFactor T (circleMap 0 1 (-t)) =
      circleMap 0 1 (-t) * ((circleMap 0 1 t + circleMap 0 1 (-t)) -
        (circleMap 0 1 T + circleMap 0 1 (-T))) := by
    unfold diskFactor
    linear_combination hm T - hm t
  rw [he, hs t, hs T, norm_mul, norm_circleMap_zero, abs_one, one_mul,
    ← Complex.ofReal_sub, Complex.norm_real, ← mul_sub]

private theorem intervalIntegrable_abs_sub_rpow (hp : -1 < p) (x a b : ℝ) :
    IntervalIntegrable (fun t => ‖t - x‖ ^ p) volume a b := by
  have h := (intervalIntegral.intervalIntegrable_cpow'
    (a := a-x) (b := b-x) (r := (p : ℂ)) (by simpa)).norm.comp_sub_right x
  simpa only [Complex.norm_cpow_real, Complex.norm_real, sub_add_cancel] using h

private theorem norm_rpow_cont_near {g : ℝ → ℝ} {x : ℝ}
    (hg : Continuous g) (hx : g x ≠ 0) (p : ℝ) :
    ∃ r > 0, ContinuousOn (fun t => ‖g t‖ ^ p) (Icc (x-r) (x+r)) := by
  obtain ⟨r, hr, hne⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (hg.continuousAt.eventually_ne hx)
  rw [Real.closedBall_eq_Icc] at hne
  exact ⟨r, hr, hg.norm.continuousOn.rpow_const fun _ ht =>
    Or.inl (norm_ne_zero_iff.mpr (hne ht))⟩

/-- Real powers of the norm of a differentiable scalar function are locally
integrable above exponent -1 if the only zeros are simple. -/
theorem locallyIntegrable_rpow_of_simple_zeros {g : ℝ → ℝ} (hg : Differentiable ℝ g)
    (hz : ∀ x, g x = 0 → deriv g x ≠ 0) (hp : -1 < p) :
    LocallyIntegrable (fun t => ‖g t‖ ^ p) volume := by
  intro x
  by_cases hx : g x = 0
  · have hd : Continuous (dslope g x) := continuousOn_univ.mp
      ((continuousOn_dslope univ_mem).mpr ⟨hg.continuous.continuousOn, hg x⟩)
    obtain ⟨r, hr, hc⟩ := norm_rpow_cont_near (x := x) hd (by simpa using hz x hx) p
    have h₁ := sub_lt_self x hr
    have h₂ := lt_add_of_pos_right x hr
    refine ⟨Icc (x-r) (x+r), Icc_mem_nhds h₁ h₂, ?_⟩
    rw [← intervalIntegrable_iff_integrableOn_Icc_of_le (h₁.trans h₂).le]
    have hcont : ContinuousOn (fun t => ‖dslope g x t‖ ^ p) (uIcc (x-r) (x+r)) := by
      rwa [uIcc_of_le (h₁.trans h₂).le]
    convert! (intervalIntegrable_abs_sub_rpow hp x _ _).mul_continuousOn hcont using 1
    funext t
    rw [← Real.mul_rpow (norm_nonneg _) (norm_nonneg _), ← norm_smul, sub_smul_dslope,
      hx, sub_zero]
  · obtain ⟨r, hr, hc⟩ := norm_rpow_cont_near hg.continuous hx p
    exact ⟨Icc (x-r) (x+r), Icc_mem_nhds (sub_lt_self _ hr) (lt_add_of_pos_right _ hr),
      hc.integrableOn_compact isCompact_Icc⟩

theorem intervalIntegrable_diskFactor (hT : T ∈ Ioo (0 : ℝ) π) (hp : -1 < p) (a b : ℝ) :
    IntervalIntegrable (fun t => ‖diskFactor T (circleMap 0 1 (-t))‖ ^ p) volume a b := by
  let g := fun t => 2 * (cos t - cos T)
  have hd (t : ℝ) : HasDerivAt g (2 * (-sin t)) t :=
    ((Real.hasDerivAt_cos t).sub_const _).const_mul _
  have hz (t : ℝ) (ht : g t = 0) : deriv g t ≠ 0 := by
    rw [(hd t).deriv]
    have he : cos t = cos T := sub_eq_zero.mp ((mul_eq_zero.mp ht).resolve_left two_ne_zero)
    have hh := Real.sin_sq_add_cos_sq t
    rw [he] at hh
    have hs : sin t ≠ 0 := by
      intro h
      rw [h] at hh
      nlinarith [Real.sin_sq_add_cos_sq T, sq_pos_of_pos (sin_pos_of_pos_of_lt_pi hT.1 hT.2)]
    exact mul_ne_zero two_ne_zero (neg_ne_zero.mpr hs)
  have h := locallyIntegrable_rpow_of_simple_zeros (fun t => (hd t).differentiableAt) hz hp
  simp_rw [norm_diskFactor_circleMap]
  rw [intervalIntegrable_iff']
  exact h.integrableOn_isCompact isCompact_uIcc

/-- Closed disk excluding the two distinguished boundary points. -/
def away (T : ℝ) : Set ℂ := closedBall (0 : ℂ) 1 \ corners T

theorem ball_subset_away (T : ℝ) : ball (0 : ℂ) 1 ⊆ away T :=
  fun _ hz => ⟨ball_subset_closedBall hz, not_corner_of_mem_ball T hz⟩

theorem diskFactor_pos (hz : z ∉ corners T) : 0 < ‖diskFactor T z‖ :=
  norm_pos_iff.mpr (mt diskFactor_eq_zero.mp hz)

theorem diskFactor_cont (T : ℝ) : Continuous (diskFactor T) := by
  unfold diskFactor
  fun_prop

/-- A local bound at each corner, with independent constants and neighborhoods.
The exponent can be negative for an exterior reciprocal derivative. -/
def CornerControl (T p : ℝ) (F : ℂ → ℂ) : Prop :=
  ContinuousOn F (away T) ∧
  ∀ a ∈ corners T, ∃ C : ℝ, ∀ᶠ z in 𝓝[away T] a, ‖F z‖ ≤ C * ‖diskFactor T z‖ ^ p

variable {F : ℂ → ℂ}

theorem CornerControl.bound (h : CornerControl T p F) :
    ∃ C : ℝ, 0 < C ∧ ∀ z ∈ away T, ‖F z‖ ≤ C * ‖diskFactor T z‖ ^ p := by
  by_contra! hbad
  choose z hz hbig using fun n : ℕ => hbad (n+1) (by positivity)
  obtain ⟨x, hx, ψ, hψ, ht⟩ := (isCompact_closedBall (0 : ℂ) 1).tendsto_subseq
    (x := z) (fun n => (hz n).1)
  have hloc : ∃ C : ℝ, ∀ᶠ y in 𝓝[away T] x, ‖F y‖ ≤ C * ‖diskFactor T y‖ ^ p := by
    by_cases hc : x ∈ corners T
    · exact h.2 x hc
    have hd := (diskFactor_cont T).norm.continuousAt.rpow_const
      (Or.inl (diskFactor_pos hc).ne' : ‖diskFactor T x‖ ≠ 0 ∨ 0 ≤ p)
    have hq := (h.1 x ⟨hx, hc⟩).norm.div hd.continuousWithinAt
      (Real.rpow_pos_of_pos (diskFactor_pos hc) p).ne'
    refine ⟨‖F x‖ / ‖diskFactor T x‖ ^ p + 1, ?_⟩
    filter_upwards [hq.eventually (gt_mem_nhds (lt_add_of_pos_right _ zero_lt_one)),
      self_mem_nhdsWithin] with y hy hy'
    exact ((div_lt_iff₀ (Real.rpow_pos_of_pos (diskFactor_pos hy'.2) p)).mp hy).le
  obtain ⟨C, hC⟩ := hloc
  have ht' : Tendsto (z ∘ ψ) atTop (𝓝[away T] x) :=
    tendsto_nhdsWithin_iff.mpr ⟨ht, Eventually.of_forall fun i => hz (ψ i)⟩
  have hu : Tendsto (fun i => (ψ i : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hψ.tendsto_atTop
  obtain ⟨i, hi, hi'⟩ := ((ht'.eventually hC).and (hu.eventually (eventually_ge_atTop C))).exists
  exact (hbig (ψ i)).not_ge (hi.trans (mul_le_mul_of_nonneg_right
    (hi'.trans (le_add_of_nonneg_right zero_le_one)) (by positivity)))

/-- Positive exponents force a continuous extension by zero at both corners. -/
theorem CornerControl.extension (h : CornerControl T p F) (hp : 0 < p) : DiskExtension F := by
  classical
  obtain ⟨C, hC, hb⟩ := h.bound
  let J : ℂ → ℂ := fun z => if z ∈ corners T then 0 else F z
  have he : EqOn J F (away T) := fun _ hz => if_neg hz.2
  refine DiskExtension.of_countable (g := J) (corners_countable T) ?_
    (he.mono (ball_subset_away T)) (fun _ hz => he ⟨sphere_subset_closedBall hz.1, hz.2⟩)
  intro x hx
  by_cases hc : x ∈ corners T
  · have hd : Tendsto (fun y => ‖diskFactor T y‖) (𝓝[closedBall (0 : ℂ) 1] x) (𝓝 0) := by
      simpa only [diskFactor_eq_zero.mpr hc, norm_zero] using
        ((diskFactor_cont T).norm.continuousWithinAt (x := x) (s := closedBall (0 : ℂ) 1)).tendsto
    have ht := (hd.rpow_const_nhds_zero hp).const_mul C
    rw [mul_zero] at ht
    rw [ContinuousWithinAt, show J x = 0 from if_pos hc]
    apply squeeze_zero_norm' _ ht
    filter_upwards [self_mem_nhdsWithin] with y hy
    by_cases hy' : y ∈ corners T
    · rw [show J y = 0 from if_pos hy', norm_zero]
      positivity
    · rw [he ⟨hy, hy'⟩]
      exact hb y ⟨hy, hy'⟩
  · apply ((h.1.congr he) x ⟨hx, hc⟩).mono_of_mem_nhdsWithin
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      ((diskFactor_cont T).continuousAt.eventually_ne (mt diskFactor_eq_zero.mp hc))] with y hy hn
    exact ⟨hy, mt diskFactor_eq_zero.mpr hn⟩

end TetrationEnergy.Single

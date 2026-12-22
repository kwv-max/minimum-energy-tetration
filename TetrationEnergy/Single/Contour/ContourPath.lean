import Mathlib.Analysis.Complex.HasPrimitives

/-!
# Deformation up to the boundary via disk primitives

The pole of the exterior coordinate becomes an ordinary interior point.
Shrink all arcs by the same real factor ρ before using a primitive on the
open disk. This permits singularities of the denominator at the endpoints
without any hypothesis about the primitive there.
-/
noncomputable section
namespace TetrationEnergy.Single.Contour
open MeasureTheory Set Filter Topology Metric
variable {N V P : ℂ → ℂ} {γ : ℝ → ℂ} {a b ρ : ℝ}

structure Denominator (V : ℂ → ℂ) : Prop where
  cont : ContinuousOn V (closedBall 0 1)
  ne : ∀ z ∈ ball (0:ℂ) 1, V z ≠ 0

/-- All input is scalar geometry or regularity, independent of degree and frequency. -/
structure Regular (V : ℂ → ℂ) (γ : ℝ → ℂ) (a b : ℝ) : Prop where
  le : a ≤ b
  cont : ContinuousOn γ (Icc a b)
  maps : MapsTo γ (Icc a b) (closedBall 0 1)
  diff : ∀ t ∈ Ioo a b, DifferentiableAt ℝ γ t
  smooth : ContinuousOn (deriv γ) (Ioo a b)
  ne : ∀ t ∈ Ioo a b, V (γ t) ≠ 0
  majorant : ∃ g : ℝ → ℝ, IntegrableOn g (Ioo a b) ∧
    ∀ ρ ∈ Icc (1/2 : ℝ) 1, ∀ t ∈ Ioo a b, ‖deriv γ t / V (ρ * γ t)‖ ≤ g t

/-- The actual pullback of N(z)/V(z) dz to the shrunk path. -/
def sample (N V : ℂ → ℂ) (γ : ℝ → ℂ) (ρ t : ℝ) : ℂ :=
  N (ρ * γ t) / V (ρ * γ t) * (ρ * deriv γ t)

theorem sample_one (N V : ℂ → ℂ) (γ : ℝ → ℂ) (t : ℝ) :
    sample N V γ 1 t = N (γ t) / V (γ t) * deriv γ t := by simp [sample]

theorem Regular.shrink (h : Regular V γ a b) (hρ : ρ ∈ Icc (1/2 : ℝ) 1)
    {t : ℝ} (ht : t ∈ Icc a b) : ‖(ρ : ℂ) * γ t‖ ≤ ρ := by
  have ht' := h.maps ht
  rw [mem_closedBall,dist_zero_right] at ht'
  have h0 : 0 ≤ ρ := le_trans (by norm_num) hρ.1
  rw [norm_mul, Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg h0]
  exact mul_le_of_le_one_right h0 ht'

theorem Regular.shrink_maps (h : Regular V γ a b) (hρ : ρ ∈ Icc (1/2 : ℝ) 1) :
    MapsTo (fun t => (ρ:ℂ) * γ t) (Icc a b) (closedBall 0 1) := by
  intro t ht
  rw [mem_closedBall,dist_zero_right]
  exact (h.shrink hρ ht).trans hρ.2

theorem Regular.shrink_open (h : Regular V γ a b) (hρ : ρ ∈ Ico (1/2 : ℝ) 1) :
    MapsTo (fun t => (ρ:ℂ) * γ t) (Icc a b) (ball 0 1) := by
  intro t ht
  rw [mem_ball,dist_zero_right]
  exact (h.shrink (Ico_subset_Icc_self hρ) ht).trans_lt hρ.2

theorem Regular.sample_cont (h : Regular V γ a b) (hV : Denominator V)
    (hN : ContinuousOn N (closedBall 0 1)) (hρ : ρ ∈ Icc (1/2 : ℝ) 1) :
    ContinuousOn (sample N V γ ρ) (Ioo a b) := by
  have hm := (h.shrink_maps hρ).mono_left Ioo_subset_Icc_self
  have hc := (continuousOn_const (c := (ρ:ℂ))).mul (h.cont.mono Ioo_subset_Icc_self)
  have hn : ∀ t ∈ Ioo a b, V ((ρ:ℂ) * γ t) ≠ 0 := by
    intro t ht
    rcases hρ.2.eq_or_lt with rfl | hr
    · simpa using h.ne t ht
    · exact hV.ne _ (h.shrink_open ⟨hρ.1,hr⟩ (Ioo_subset_Icc_self ht))
  exact ((hN.comp hc hm).div (hV.cont.comp hc hm) hn).mul (continuousOn_const.mul h.smooth)

theorem Regular.sample_bound (h : Regular V γ a b)
    (hN : ContinuousOn N (closedBall 0 1)) :
    ∃ G : ℝ → ℝ, IntegrableOn G (Ioo a b) ∧
      ∀ ρ ∈ Icc (1/2 : ℝ) 1, ∀ t ∈ Ioo a b, ‖sample N V γ ρ t‖ ≤ G t := by
  obtain ⟨M,hM⟩ := (isCompact_closedBall (0:ℂ) 1).exists_bound_of_continuousOn hN
  obtain ⟨g,hg,hb⟩ := h.majorant
  refine ⟨fun t => |M| * g t, hg.const_mul _, ?_⟩
  intro ρ hρ t ht
  have h0 : 0 ≤ ρ := le_trans (by norm_num) hρ.1
  have h1 : ‖(ρ:ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg h0]
    exact hρ.2
  have h2 := (hM _ (h.shrink_maps hρ (Ioo_subset_Icc_self ht))).trans (le_abs_self M)
  unfold sample
  rw [show N (ρ * γ t) / V (ρ * γ t) * (ρ * deriv γ t) =
      N (ρ * γ t) * ρ * (deriv γ t / V (ρ * γ t)) by ring, norm_mul,norm_mul]
  exact mul_le_mul ((mul_le_of_le_one_right (norm_nonneg _) h1).trans h2)
    (hb ρ hρ t ht) (norm_nonneg _) (abs_nonneg _)

theorem Regular.sample_integrable (h : Regular V γ a b) (hV : Denominator V)
    (hN : ContinuousOn N (closedBall 0 1)) (hρ : ρ ∈ Icc (1/2 : ℝ) 1) :
    IntervalIntegrable (sample N V γ ρ) volume a b := by
  obtain ⟨G,hG,hb⟩ := h.sample_bound hN
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le h.le]
  refine Integrable.mono' hG ((h.sample_cont hV hN hρ).aestronglyMeasurable measurableSet_Ioo) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  exact hb ρ hρ t ht

theorem near_one : ∀ᶠ ρ in 𝓝[<] (1:ℝ), ρ ∈ Ico (1/2 : ℝ) 1 := by
  filter_upwards [self_mem_nhdsWithin,
    (lt_mem_nhds (show (1/2:ℝ) < 1 by norm_num)).filter_mono nhdsWithin_le_nhds] with r hr hr'
  exact ⟨hr'.le,hr⟩

theorem Regular.sample_limit (h : Regular V γ a b) (hV : Denominator V)
    (hN : ContinuousOn N (closedBall 0 1)) {t : ℝ} (ht : t ∈ Ioo a b) :
    Tendsto (fun ρ => sample N V γ ρ t) (𝓝[<] (1:ℝ)) (𝓝 (sample N V γ 1 t)) := by
  have hr : Tendsto (fun ρ : ℝ => (ρ:ℂ)) (𝓝[<] (1:ℝ)) (𝓝 1) := by
    simpa using (Complex.continuous_ofReal.continuousWithinAt
      (s := Iio (1:ℝ)) (x := (1:ℝ))).tendsto
  have hz : Tendsto (fun ρ : ℝ => (ρ:ℂ)*γ t) (𝓝[<] (1:ℝ))
      (𝓝[closedBall 0 1] (γ t)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨by simpa using hr.mul_const (γ t), ?_⟩
    filter_upwards [near_one] with ρ hρ
    exact h.shrink_maps (Ico_subset_Icc_self hρ) (Ioo_subset_Icc_self ht)
  have hm := h.maps (Ioo_subset_Icc_self ht)
  rw [sample_one]
  simpa only [sample,one_mul,Pi.div_apply,Function.comp_apply] using
    (((hN _ hm).tendsto.comp hz).div ((hV.cont _ hm).tendsto.comp hz) (h.ne t ht)).mul
      (hr.mul_const (deriv γ t))

theorem Regular.primitive_eq (h : Regular V γ a b) (hV : Denominator V)
    (hN : ContinuousOn N (closedBall 0 1))
    (hP : ∀ z ∈ ball (0:ℂ) 1, HasDerivAt P (N z / V z) z) (hρ : ρ ∈ Ico (1/2 : ℝ) 1) :
    (∫ t in Ioo a b, sample N V γ ρ t) = P (ρ * γ b) - P (ρ * γ a) := by
  have hc : ContinuousOn P (ball 0 1) :=
    fun z hz => (hP z hz).continuousAt.continuousWithinAt
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le h.le]
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le h.le
    (hc.comp (continuousOn_const.mul h.cont) (h.shrink_open hρ)) ?_
    (h.sample_integrable hV hN (Ico_subset_Icc_self hρ))
  intro t ht
  exact (hP _ (h.shrink_open hρ (Ioo_subset_Icc_self ht))).comp t
    ((h.diff t ht).hasDerivAt.const_mul (ρ:ℂ))

/-- Each regular arc computes the same limit of primitive differences for its endpoints. -/
theorem Regular.primitive_limit (h : Regular V γ a b) (hV : Denominator V)
    (hN : ContinuousOn N (closedBall 0 1))
    (hP : ∀ z ∈ ball (0:ℂ) 1, HasDerivAt P (N z / V z) z) :
    Tendsto (fun ρ : ℝ => P (ρ * γ b) - P (ρ * γ a)) (𝓝[<] (1:ℝ))
      (𝓝 (∫ t in Ioo a b, sample N V γ 1 t)) := by
  obtain ⟨G,hG,hb⟩ := h.sample_bound hN
  have hs := tendsto_integral_filter_of_dominated_convergence
    (F := sample N V γ) (f := sample N V γ 1) (l := 𝓝[<] (1:ℝ)) G
    (near_one.mono fun ρ hρ =>
      (h.sample_cont hV hN (Ico_subset_Icc_self hρ)).aestronglyMeasurable measurableSet_Ioo)
    (by
      filter_upwards [near_one] with ρ hρ
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      exact hb ρ (Ico_subset_Icc_self hρ) t ht) hG (by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      exact h.sample_limit hV hN ht)
  exact hs.congr' (near_one.mono fun _ hρ => h.primitive_eq hV hN hP hρ)

end TetrationEnergy.Single.Contour

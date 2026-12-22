import TetrationEnergy.Single.Contour.ContourTest

/-!
# Direct analytic pairing on the right arc

Apply the deformed-contour estimate first to A(ρz), uniformly in ρ.
Only the original arc requires a boundary majorant when ρ tends to 1.
In particular no growth estimate for A on the boundary itself is used
to control the constant.
-/
noncomputable section
namespace TetrationEnergy.Single.Contour
open MeasureTheory Real Set Filter Topology Metric
variable {A U V : ℂ → ℂ} {κ K T ρ : ℝ} {n : ℕ}

/-- The majorant has no uniformity requirement in the test function.
It is used solely for passing to that test function's boundary values. -/
structure Test (T : ℝ) (V A : ℂ → ℂ) (K : ℝ) : Prop where
  diff : DifferentiableOn ℂ A (ball 0 1)
  growth : Growth A K
  trace : ∀ t ∈ Ioo (-T) T, Tendsto (fun ρ : ℝ => A (ρ * circleMap 0 1 t))
    (𝓝[<] (1:ℝ)) (𝓝 (A (circleMap 0 1 t)))
  majorant : ∃ b : ℝ → ℝ, IntegrableOn b (Ioo (-T) T) ∧ ∀ᶠ (ρ : ℝ) in 𝓝[<] (1:ℝ),
    ∀ t ∈ Ioo (-T) T, ‖A (ρ * circleMap 0 1 t) / V (circleMap 0 1 t)‖ ≤ b t

def dilate (ρ : ℝ) (A : ℂ → ℂ) (z : ℂ) : ℂ := A (ρ*z)

theorem dilate_norm (hρ : ρ ∈ Ico (1/2:ℝ) 1) (z : ℂ) : ‖(ρ:ℂ) * z‖ ≤ ‖z‖ := by
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by linarith [hρ.1] : 0 ≤ ρ)]
  exact mul_le_of_le_one_left (norm_nonneg _) hρ.2.le

theorem dilate_maps (hρ : ρ ∈ Ico (1/2:ℝ) 1) :
    MapsTo (fun z : ℂ => (ρ:ℂ)*z) (closedBall 0 1) (ball 0 1) := by
  intro z hz
  rw [mem_closedBall,dist_zero_right] at hz
  rw [mem_ball,dist_zero_right,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  have hp : 0 ≤ ρ := by linarith [hρ.1]
  rw [abs_of_nonneg hp]
  exact (mul_le_of_le_one_right hp hz).trans_lt hρ.2

theorem Test.dilate_cont (h : Test T V A K) (hρ : ρ ∈ Ico (1/2:ℝ) 1) :
    ContinuousOn (dilate ρ A) (closedBall 0 1) :=
  h.diff.continuousOn.comp (continuousOn_const.mul continuousOn_id) (dilate_maps hρ)

theorem Test.dilate_diff (h : Test T V A K) (hρ : ρ ∈ Ico (1/2:ℝ) 1) :
    DifferentiableOn ℂ (dilate ρ A) (ball 0 1) :=
  h.diff.comp (by fun_prop : DifferentiableOn ℂ (fun z : ℂ => (ρ:ℂ)*z) (ball 0 1))
    ((dilate_maps hρ).mono_left ball_subset_closedBall)

theorem Growth.dilate_growth (h : Growth A K) (hρ : ρ ∈ Ico (1/2:ℝ) 1) :
    Growth (dilate ρ A) K := by
  intro z hz
  have hz' : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  apply (h _ (dilate_maps hρ (ball_subset_closedBall hz))).trans
  apply div_le_div_of_nonneg_left h.nonneg (Real.sqrt_pos.2 ?_) (Real.sqrt_le_sqrt ?_)
  · nlinarith [norm_nonneg z]
  · exact sub_le_sub_left (pow_le_pow_left₀ (norm_nonneg _) (dilate_norm hρ z) 2) _

theorem arcTrace_mul (U V : ℂ → ℂ) (d : Data n) (z : ℂ) (t : ℝ) :
    arcTrace U V d 0 t * z =
    (numerator U d 0 (circleMap 0 1 t) * circleMap 0 1 t) * (z / V (circleMap 0 1 t)) := by
  unfold arcTrace numerator
  dsimp only
  ring

theorem Test.pair_cont (hA : Test T V A K) (h : Geometry κ T U V)
    (d : Data n) (hρ : ρ ∈ Ico (1/2:ℝ) 1) :
    ContinuousOn (fun t => arcTrace U V d 0 t * dilate ρ A (circleMap 0 1 t)) (Ioo (-T) T) := by
  have hc := h.arc.cont.mono Ioo_subset_Icc_self
  have hm := h.arc.maps.mono_left Ioo_subset_Icc_self
  simp_rw [arcTrace_mul]
  exact (((numerator_cont h.cont d 0).comp hc hm).mul hc).mul
    (((hA.dilate_cont hρ).comp hc hm).div (h.den.cont.comp hc hm) h.arc.ne)

theorem Test.pair_majorant (hA : Test T V A K) (h : Geometry κ T U V) (d : Data n) :
    ∃ g : ℝ → ℝ, IntegrableOn g (Ioo (-T) T) ∧ ∀ᶠ ρ in 𝓝[<] (1:ℝ),
      ∀ t ∈ Ioo (-T) T, ‖arcTrace U V d 0 t * dilate ρ A (circleMap 0 1 t)‖ ≤ g t := by
  obtain ⟨b,hb,hs⟩ := hA.majorant
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (((numerator_cont h.cont d 0).comp h.arc.cont h.arc.maps).mul h.arc.cont)
  refine ⟨fun t => |M| * b t,hb.const_mul _,?_⟩
  filter_upwards [hs] with ρ hρ
  intro t ht
  rw [arcTrace_mul,norm_mul]
  exact mul_le_mul ((hM t (Ioo_subset_Icc_self ht)).trans (le_abs_self M))
    (hρ t ht) (norm_nonneg _) (abs_nonneg _)

theorem Test.pair_integrable (hA : Test T V A K) (h : Geometry κ T U V) (d : Data n) :
    IntervalIntegrable (fun t => arcTrace U V d 0 t * A (circleMap 0 1 t)) volume (-T) T := by
  obtain ⟨g,hg,hb⟩ := hA.pair_majorant h d
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le h.arc.le]
  apply Integrable.mono' hg
  · let F := fun ρ : ℝ => if ρ ∈ Ico (1/2:ℝ) 1 then
      (fun t => arcTrace U V d 0 t * dilate ρ A (circleMap 0 1 t)) else fun _ : ℝ => (0:ℂ)
    apply aestronglyMeasurable_of_tendsto_ae (𝓝[<] (1:ℝ)) (f := F)
    · intro ρ
      unfold F
      split
      next hρ => exact (hA.pair_cont h d hρ).aestronglyMeasurable measurableSet_Ioo
      next => exact aestronglyMeasurable_const
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      apply ((hA.trace t ht).const_mul (arcTrace U V d 0 t)).congr'
      filter_upwards [near_one] with ρ hρ
      simp only [F,if_pos hρ,dilate]
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact le_of_tendsto ((hA.trace t ht).const_mul (arcTrace U V d 0 t)).norm
      (hb.mono fun ρ hρ => hρ t ht)

theorem Test.pair_limit (hA : Test T V A K) (h : Geometry κ T U V) (d : Data n) :
    Tendsto (fun ρ : ℝ => arcPair T U V d (dilate ρ A)) (𝓝[<] (1:ℝ))
      (𝓝 (arcPair T U V d A)) := by
  obtain ⟨g,hg,hb⟩ := hA.pair_majorant h d
  simp only [arcPair,intervalIntegral.integral_of_le h.arc.le,integral_Ioc_eq_integral_Ioo]
  apply tendsto_integral_filter_of_dominated_convergence g _ _ hg
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact (hA.trace t ht).const_mul (arcTrace U V d 0 t)
  · filter_upwards [near_one] with ρ hρ
    exact (hA.pair_cont h d hρ).aestronglyMeasurable measurableSet_Ioo
  · filter_upwards [hb] with ρ hρ
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact hρ t ht

/-- The constant depends only on geometry. The test function and its
boundary majorant may vary with n and d. -/
theorem arcPair_bound (h : Geometry κ T U V) :
    ∃ C : ℝ, 0 < C ∧ ∀ {n : ℕ} (d : Data n) {A : ℂ → ℂ} {K : ℝ},
      Test T V A K → ‖arcPair T U V d A‖ ≤ C * K * κ^(n+1) * ‖d.tail‖ := by
  obtain ⟨C,hC,hb⟩ := arcPair_bound_cont h
  refine ⟨C,hC,?_⟩
  intro n d A K hA
  apply le_of_tendsto (hA.pair_limit h d).norm
  filter_upwards [near_one] with ρ hρ
  exact hb d (hA.dilate_cont hρ) (hA.dilate_diff hρ) (hA.growth.dilate_growth hρ)

end TetrationEnergy.Single.Contour

import TetrationEnergy.Single.Contour.ContourMargins

/-!
# The part of the path passing through infinity

Start with a bounded-speed arc γ from the origin in the reflected disk.
Composing with r ↦ √r replaces a quadratic distance gap by a linear one.
Although its new speed can grow as r^(-1/2), the extra factor |γ| in the
differential cancels that loss.
-/
noncomputable section
namespace TetrationEnergy.Single.Contour
open Set Filter Topology Metric MeasureTheory Real
variable {X U : ℂ → ℂ} {γ : ℝ → ℂ} {c κ L T d D : ℝ}

theorem SmoothPiece.radial (hγ : SmoothPiece γ D) (hz : γ 0 = 0)
    {r : ℝ} (hr : r ∈ Ioo (0:ℝ) 1) : ‖γ r‖ ≤ D*r := by
  have hs : Ioo (0:ℝ) r ⊆ Ioo 0 1 := Ioo_subset_Ioo_right hr.2.le
  have hm : AEStronglyMeasurable (deriv γ) (volume.restrict (Ioo 0 r)) :=
    (hγ.smooth.mono hs).aestronglyMeasurable measurableSet_Ioo
  have hb : ∀ᵐ t ∂volume.restrict (Ioo (0:ℝ) r), ‖deriv γ t‖ ≤ D := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact hγ.speed _ (hs ht)
  have hi : IntervalIntegrable (deriv γ) volume 0 r := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hr.1.le]
    exact Integrable.mono' (integrable_const D) hm hb
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hr.1.le
    (hγ.cont.mono (Icc_subset_Icc_right hr.2.le)) (fun t ht => (hγ.diff t (hs ht)).hasDerivAt) hi
  rw [hz,sub_zero,intervalIntegral.integral_of_le hr.1.le,integral_Ioc_eq_integral_Ioo] at he
  rw [← he]
  apply (norm_integral_le_of_norm_le (integrable_const D) hb).trans
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hr.1.le,
    intervalIntegral.integral_const,sub_zero,smul_eq_mul,mul_comm]

theorem sqrt_unit {r : ℝ} (hr : r ∈ Ioo (0:ℝ) 1) : Real.sqrt r ∈ Ioo (0:ℝ) 1 :=
  ⟨Real.sqrt_pos.mpr hr.1,(Real.sqrt_lt hr.1.le zero_le_one).mpr (by simpa using hr.2)⟩

theorem SmoothPiece.sqrt_diff (hγ : SmoothPiece γ D) {r : ℝ} (hr : r ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (γ ∘ Real.sqrt) ((1 / (2*Real.sqrt r)) • deriv γ (Real.sqrt r)) r :=
  (hγ.diff _ (sqrt_unit hr)).hasDerivAt.scomp r (Real.hasDerivAt_sqrt hr.1.ne')

theorem SmoothPiece.sqrt_speed (hγ : SmoothPiece γ D) {r : ℝ} (hr : r ∈ Ioo (0:ℝ) 1) :
    ‖deriv (γ ∘ Real.sqrt) r‖ ≤ (D/2) * r^(-(1/2:ℝ)) := by
  have hs := (sqrt_unit hr).1
  rw [(hγ.sqrt_diff hr).deriv,norm_smul,Real.norm_of_nonneg (by positivity),
    Real.rpow_neg hr.1.le, ← Real.sqrt_eq_rpow]
  apply (mul_le_mul_of_nonneg_left (hγ.speed _ (sqrt_unit hr))
    (show 0 ≤ 1/(2*Real.sqrt r) by positivity)).trans
  exact le_of_eq (by ring)

theorem SmoothPiece.sqrt_smooth (hγ : SmoothPiece γ D) :
    ContinuousOn (deriv (γ ∘ Real.sqrt)) (Ioo 0 1) := by
  have hm : MapsTo Real.sqrt (Ioo 0 1) (Ioo 0 1) := fun _ ht => sqrt_unit ht
  have hc : ContinuousOn (fun r : ℝ => 1/(2*Real.sqrt r)) (Ioo 0 1) :=
    continuousOn_const.div (continuousOn_const.mul continuous_sqrt.continuousOn)
      (fun r hr => mul_ne_zero two_ne_zero (Real.sqrt_pos.mpr hr.1).ne')
  exact (hc.smul (hγ.smooth.comp continuous_sqrt.continuousOn hm)).congr
    (fun r hr => (hγ.sqrt_diff hr).deriv)

/-- A quadratic gap in a bounded-speed parameter suffices. -/
theorem pole_chain_small (hκ : 0 < κ) (hx : DiskGeometry T d X)
    (hu : ExteriorMap L κ T d X U) (hγ : SmoothPiece γ D) (hz : γ 0 = 0)
    (hc : 0 < c) (hr : ∀ x ∈ Ioo (0:ℝ) 1, ‖γ x‖ ≤ 1/2)
    (hg : ∀ x ∈ Ioo (0:ℝ) 1, (farthest U (γ x))^2 + c*x^2 ≤ κ^2) :
    Chain κ U (exteriorDen T U) 0 (γ 1) := by
  obtain ⟨C,hC,hb⟩ := inverse_radial hx.angle hu.reciprocal (by linarith [hu.exponent])
  let M := (D/2) * (C * (1/2:ℝ)^(1/2-d))
  have hD := hγ.nonneg
  have hM : 0 ≤ M := by unfold M; positivity
  have hm (ρ : ℝ) (hρ : ρ ∈ Icc (1/2:ℝ) 1) (r : ℝ) (hr' : r ∈ Ioo (0:ℝ) 1) :
      ‖deriv (γ ∘ Real.sqrt) r / exteriorDen T U (ρ * (γ ∘ Real.sqrt) r)‖ ≤
      M * r^(-(1/2:ℝ)) := by
    have hu' : ‖γ (Real.sqrt r)‖ ≤ 1-1/2 := by linarith [hr _ (sqrt_unit hr')]
    have hb' := hb (1/2) (by norm_num) _ hu' ρ hρ
    have hpos := hr'.1
    rw [div_eq_mul_inv,norm_mul]
    exact (mul_le_mul (hγ.sqrt_speed hr') hb' (norm_nonneg _) (by positivity)).trans_eq
      (by unfold M; ring)
  have hreg : Regular (exteriorDen T U) (γ ∘ Real.sqrt) 0 1 := by
    have hcc : ContinuousOn (γ ∘ Real.sqrt) (Icc 0 1) := by
      exact hγ.cont.comp continuous_sqrt.continuousOn
        (fun r hr' => ⟨Real.sqrt_nonneg r,(Real.sqrt_le_iff.mpr ⟨zero_le_one, by simpa using hr'.2⟩)⟩)
    have hh : ∀ r ∈ Ioo (0:ℝ) 1, ‖(γ ∘ Real.sqrt) r‖ < 1 :=
      fun _ hr' => (hr _ (sqrt_unit hr')).trans_lt (by norm_num)
    exact ⟨zero_le_one,hcc,smooth_piece_maps hcc hh,
      fun _ ht => (hγ.sqrt_diff ht).differentiableAt, hγ.sqrt_smooth,
      fun r ht => hu.den_ne (ball_subset_away T (mem_ball_zero_iff.mpr (hh r ht))),
      _,unit_power (by norm_num : (-1:ℝ) < -(1/2)) M,hm⟩
  suffices Infinity κ U (exteriorDen T U) (γ ∘ Real.sqrt) (c/(2*κ^2)) (D*M) by
    simpa only [Function.comp_apply,Real.sqrt_zero,Real.sqrt_one,hz] using Chain.infinity this
  refine ⟨hreg,by positivity,by positivity,fun _ ht => hr _ (sqrt_unit ht),?_,?_⟩
  · intro r hr' t ht
    have h := hg _ (sqrt_unit hr')
    rw [Real.sq_sqrt hr'.1.le] at h
    apply (pow_le_pow_left₀ (norm_nonneg _) (segment_bound U _ t ht) 2).trans
    rw [show κ^2*(1-2*(c/(2*κ^2))*r) = κ^2-c*r by field_simp]
    exact le_sub_iff_add_le.mpr h
  · intro r hr'
    have hs := (sqrt_unit hr').1
    have hb' := hm 1 (by norm_num) r hr'
    rw [Complex.ofReal_one,one_mul,Real.rpow_neg hr'.1.le, ← Real.sqrt_eq_rpow] at hb'
    exact (mul_le_mul (hγ.radial hz (sqrt_unit hr')) hb' (norm_nonneg _)
      (by positivity)).trans_eq (by field_simp)

end TetrationEnergy.Single.Contour

import TetrationEnergy.WeldingHeight

/-! The normalized primitive of a positive speed and its actual inverse
on the real height interval. Values off the stated intervals play no role. -/

set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single
open MeasureTheory Set Filter Topology Welding

/-- Normalize travel time so the endpoints have heights −1 and 0. -/
def recoveredAbel (v : ℝ → ℝ) (x : ℝ) : ℝ := time v x / time v 1 - 1

/-- Invert the normalized primitive on the unit segment. -/
def recoveredInverse (v : ℝ → ℝ) : ℝ → ℝ :=
  Function.invFunOn (recoveredAbel v) (Icc 0 1)

namespace Recover

variable {a b x y h : ℝ} {v : ℝ → ℝ}

theorem top_pos (hv : Speed a b v) : 0 < b :=
  hv.pos.trans_le ((hv.lower 0 (left_mem_Icc.mpr zero_le_one)).trans
    (hv.upper 0 (left_mem_Icc.mpr zero_le_one)))

theorem reciprocal_continuous (hv : Speed a b v) :
    ContinuousOn (fun x => (v x)⁻¹) (Icc 0 1) :=
  hv.cont.inv₀ (fun x hx => (hv.pos.trans_le (hv.lower x hx)).ne')

theorem integrable (hv : Speed a b v) (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1)
    (hxy : x ≤ y) : IntervalIntegrable (fun t => (v t)⁻¹) volume x y :=
  ((reciprocal_continuous hv).mono (Icc_subset_Icc hx.1 hy.2)).intervalIntegrable_of_Icc hxy

theorem time_sub (hv : Speed a b v) (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1)
    (hxy : x ≤ y) : time v y - time v x = ∫ t in x..y, (v t)⁻¹ :=
  sub_eq_iff_eq_add'.mpr (intervalIntegral.integral_add_adjacent_intervals
    (integrable hv (left_mem_Icc.mpr zero_le_one) hx hx.1) (integrable hv hx hy hxy)).symm

theorem time_mono (hv : Speed a b v) : StrictMonoOn (time v) (Icc 0 1) := by
  intro x hx y hy hxy
  have he := time_sub hv hx hy hxy.le
  apply lt_of_le_of_ne
  · rw [← sub_nonneg,he]
    exact intervalIntegral.integral_nonneg hxy.le (fun t ht =>
      (inv_pos.mpr (hv.pos.trans_le (hv.lower t (Icc_subset_Icc hx.1 hy.2 ht)))).le)
  · intro h
    have h₁ := hv.inverse_dist hx hy
    rw [h,sub_self,abs_zero,mul_zero] at h₁
    exact hxy.ne (sub_eq_zero.mp (abs_nonpos_iff.mp h₁))

theorem time_pos (hv : Speed a b v) : 0 < time v 1 := by
  simpa only [time,intervalIntegral.integral_same] using
    time_mono hv (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_lt_one

theorem time_bound (hv : Speed a b v) : 1 ≤ b * time v 1 := by
  have he := hv.inverse_dist (right_mem_Icc.mpr zero_le_one) (left_mem_Icc.mpr zero_le_one)
  rwa [show time v 0 = 0 by simp [time],sub_zero,sub_zero,abs_one,abs_of_pos (time_pos hv)] at he

theorem abel_derivative (hv : Speed a b v) (hx : x ∈ Icc (0:ℝ) 1) :
    HasDerivWithinAt (recoveredAbel v) ((v x)⁻¹ / time v 1) (Icc 0 1) x := by
  have hmem : Fact (x ∈ Icc (0:ℝ) 1) := ⟨hx⟩
  have hd : HasDerivWithinAt (time v) ((v x)⁻¹) (Icc 0 1) x :=
    intervalIntegral.integral_hasDerivWithinAt_right
      (integrable hv (left_mem_Icc.mpr zero_le_one) hx hx.1)
      ((reciprocal_continuous hv).stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc x)
      (reciprocal_continuous hv x hx)
  exact (hd.div_const (time v 1)).sub_const 1

theorem abel_continuous (hv : Speed a b v) : ContinuousOn (recoveredAbel v) (Icc 0 1) :=
  fun _ hx => (abel_derivative hv hx).continuousWithinAt

theorem abel_mono (hv : Speed a b v) : StrictMonoOn (recoveredAbel v) (Icc 0 1) :=
  fun _ hx _ hy hxy => sub_lt_sub_right
    ((div_lt_div_iff_of_pos_right (time_pos hv)).mpr (time_mono hv hx hy hxy)) 1

theorem abel_ends (hv : Speed a b v) : recoveredAbel v 0 = -1 ∧ recoveredAbel v 1 = 0 := by
  simp only [recoveredAbel,show time v 0 = 0 by simp [time],zero_div,zero_sub,
    div_self (time_pos hv).ne',sub_self,and_self]

theorem abel_iff_time (hv : Speed a b v) :
    recoveredAbel v x = h ↔ time v x = (h+1) * time v 1 := by
  rw [recoveredAbel,sub_eq_iff_eq_add,div_eq_iff (time_pos hv).ne']

theorem abel_bijective (hv : Speed a b v) :
    BijOn (recoveredAbel v) (Icc 0 1) (Icc (-1) 0) := by
  have hm := (abel_mono hv).monotoneOn
  refine ⟨fun x hx => ?_,(abel_mono hv).injOn,?_⟩
  · rw [← (abel_ends hv).2,← (abel_ends hv).1]
    exact ⟨hm (left_mem_Icc.mpr zero_le_one) hx hx.1,hm hx (right_mem_Icc.mpr zero_le_one) hx.2⟩
  · intro h hh
    obtain ⟨x,⟨hx,he⟩,_⟩ := hv.height_exists_unique (s := h+1)
      ⟨by linarith [hh.1],by linarith [hh.2]⟩
    exact ⟨x,hx,(abel_iff_time hv).mpr he⟩

theorem inverse (hv : Speed a b v) :
    InvOn (recoveredInverse v) (recoveredAbel v) (Icc 0 1) (Icc (-1) 0) :=
  (abel_bijective hv).invOn_invFunOn

theorem inverse_bijective (hv : Speed a b v) :
    BijOn (recoveredInverse v) (Icc (-1) 0) (Icc 0 1) :=
  (inverse hv).symm.bijOn (abel_bijective hv).surjOn.mapsTo_invFunOn (abel_bijective hv).mapsTo

theorem inverse_time (hv : Speed a b v) (hh : h ∈ Icc (-1:ℝ) 0) :
    time v (recoveredInverse v h) = (h+1) * time v 1 :=
  (abel_iff_time hv).mp ((inverse hv).2 hh)

theorem inverse_continuous (hv : Speed a b v) :
    ContinuousOn (recoveredInverse v) (Icc (-1) 0) := by
  have hp := mul_pos (top_pos hv) (time_pos hv)
  rw [Metric.continuousOn_iff]
  intro x hx ε hε
  refine ⟨ε / (b * time v 1),div_pos hε hp,?_⟩
  intro y hy hxy
  have h := hv.inverse_dist ((inverse_bijective hv).mapsTo hy) ((inverse_bijective hv).mapsTo hx)
  rw [inverse_time hv hy,inverse_time hv hx,← sub_mul,add_sub_add_right_eq_sub,
    abs_mul,abs_of_pos (time_pos hv)] at h
  rw [Real.dist_eq] at hxy ⊢
  exact h.trans_lt (by linarith only [(lt_div_iff₀ hp).mp hxy])

end Recover

end TetrationEnergy.Single


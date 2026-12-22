import TetrationEnergy.Single.Band.BandCeiling

/-! Shape of the extended strip using only the two scalar calibrations
for the middle row. The angular bounds come from the transition map. -/

set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Band
open Complex Set Weld Warp Fixed
open Fixed.Gluing (period)
open scoped Real

def Calibration (L A s : ℝ) : Prop :=
  (L = Real.log 2 ∧ A = 0.0594 ∧ s ∈ Icc (-2.083) (-2.055)) ∨
  (L = 1 ∧ A = 0.0974 ∧ s ∈ Icc (-1.873) (-1.804))

namespace Calibration
variable {L A s : ℝ} (a : Calibration L A s)
include a

theorem upper : s < -1.77 := by
  rcases a with ⟨_,_,h⟩|⟨_,_,h⟩ <;> linarith only [h.2]

theorem floor {t : ℝ} (ht : |t| ≤ 5.5) : Orbit.floorHeight t ≤ s - A*|t| := by
  have hh : Orbit.floorHeight t ≤ -2.43 := by
    unfold Orbit.floorHeight
    linarith only [le_max_left 0 (|t|-5)]
  rcases a with ⟨_,rfl,h⟩|⟨_,rfl,h⟩ <;> linarith only [hh,h.1,ht]

theorem overlap {z : ℂ} (hr : |z.re| ≤ 7.6)
    (hl : s-A*|z.re| ≤ z.im) (hu : z.im ≤ s) :
    (G L z).im + θ L ∈ Ioo (-1.55) (-0.03) := by
  have hi := hu.trans a.upper.le
  rcases a with ⟨rfl,rfl,h⟩|⟨rfl,rfl,h⟩
  · obtain ⟨hx,hy,-⟩ := two_overlap hr
      (by linarith only [hl,h.1,abs_nonneg z.re]) hi
    exact ⟨hx,hy⟩
  obtain ⟨hx,hy,-⟩ := e_overlap hr (by linarith only [hl,h.1,hr]) hi
  exact ⟨by linarith only [hx],hy⟩

end Calibration

namespace Data
variable {L c T A t x : ℝ} {u : Cb} (d : Data L u c T A)
  (a : Calibration L A (middle L u c T))
include d a

theorem lower_row (hx : |x| ≤ 8.5) :
    (extended L u c (point x (T-π))).im ∈ Ioo (-1.55) (-0.03) := by
  have hm : point x (T-π) ∈ Maps.slab T := point_closedFlat.mpr (Orbit.hneg T)
  have hg : gap u c (point x (T-π)) < 0 := by
    rw [gap,point_im,point_re]
    linarith only [d.tau_lower x,d.upper_height,Real.pi_gt_three]
  have hb := d.core_base hx (right_mem_Icc.mpr (le_add_of_nonneg_right Real.pi_pos.le))
  have hr := (d.basic_re hb).1
  rw [point_re] at hr
  let w := Φ L u c (point x (T+π)) - period
  have hw : |w.re| ≤ 7.6 := by
    rw [show w.re = (Φ L u c (point x (T+π))).re by simp [w,Gluing.period_re]]
    linarith only [hx,hr]
  have hh : middle L u c T-A*|w.re| ≤ w.im ∧ w.im ≤ middle L u c T := by
    simp only [w,sub_re,Gluing.period_re,sub_zero,sub_im,period_im]
    exact d.middle_row hx
  rw [(d.single_lower (slab_subset T hm) hg (by rwa [point_re])).1,
    point_add_period,Gluing.down,add_im,mul_I_im,ofReal_re]
  exact a.overlap hw hh.1 hh.2

theorem lower_profile (ht : |t| ≤ 5.5) :
    profile (extended L u c) t (T-π) ∈ Ioo (-1.55) (-0.03) :=
  d.lower_row a (d.source_core ht (Orbit.hneg T)).le

theorem ordered : Maps.Ordered L T (extended L u c) := by
  apply Maps.Ordered.of_bounds d.extension (H := -1.77)
  · intro r hr
    have hl := d.lower_profile a hr
    exact ⟨by linarith only [(d.middle_profile hr).2,a.upper,abs_nonneg r],
      ⟨by linarith only [hl.1],hl.2⟩,d.upper_profile hr,(d.zero_row hr).1⟩
  exact fun _ hr _ hy => (d.far hr (Ioo_subset_Icc_self hy)).1

theorem welded : Maps.Welded L T (extended L u c) := ⟨d.ordered a,d.seam⟩

theorem shape : Orbit.Shape L T (extended L u c) :=
  ⟨d.welded a,fun _ ht => ⟨lt_trans (d.lower_profile a ht).2 (by norm_num),
    (d.upper_profile ht).1,(d.zero_row ht).1⟩,
   fun _ ht => (a.floor ht).trans (d.middle_profile ht).1,
   d.ceiling,fun _ ht => (d.zero_row ht).2,
   fun _ ht _ hy => d.far ht (Ioo_subset_Icc_self hy)⟩

end Data
end TetrationEnergy.Single.Band

import TetrationEnergy.Single.Seams.SignWeldContour
import TetrationEnergy.Single.Band.BandField

/-!
# Horizontal profiles on the central portion of a compatible extension

For |r| ≤ 6 and T ≤ y ≤ T+π, horizontal inversion takes place entirely
inside the original band. There the sign theorem gives strict decrease
on the positive half of each profile. The signed and absolute bounds
are deduced before any ordering assumption on the extended strip.
-/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Band.Data
open Set Real Filter Topology Fixed Weld Warp
variable {L c T A y x r : ℝ} {u : Cb} {σ : ℂ → ℂ} {z : ℂ}

private theorem middle_mem (hy : y ∈ Icc T (T+π)) : y ∈ Ioo (T-π) (T+2*π) :=
  ⟨by linarith only [hy.1,pi_pos],by linarith only [hy.2,pi_pos]⟩

variable (d : Data L u c T A)
    (g : Maps.Extension L T σ) (hi : Maps.Compatible L T (χ L u c) σ)
include d

theorem middle_band (hx : |x| ≤ 8.5) (hy : y ∈ Icc T (T+π)) :
    point x y ∈ band (tau u c) (upper (tau u c)) := by
  rw [point_band,upper]
  exact ⟨by linarith only [d.tau_core hx,hy.1],
    by linarith only [d.tau_lower x,d.upper_height,hy.2,pi_gt_three]⟩

include hi

theorem middle_agrees (hz : z ∈ base u c) (hs : z ∈ Maps.slab T) :
    σ z = Φ L u c z := by
  have he : χ L u c (Φ L u c z) = z := d.p.vert.chi_closed_left d.p.edges hz
  have h := hi _ (d.p.vert.maps_closed d.p.edges hz) (by rw [he]; exact hs)
  rwa [he] at h

include g

theorem middle_source (hr : |r| ≤ 6) (hy : y ∈ Icc T (T+π)) :
    source σ r y ∈ band (tau u c) (upper (tau u c)) := by
  have hm := Ioo_subset_Icc_self (middle_mem hy)
  have he (t : ℝ) (ht : |t| = 8.5) : 6 < |horizontal σ y t| := by
    have hb := band_subset _ _ (d.middle_band ht.le hy)
    have hh := (d.basic_re hb).2
    rw [point_re,ht] at hh
    rw [horizontal,d.middle_agrees hi hb (point_closedFlat.mpr hm)]
    linarith only [hh]
  have hz : horizontal σ y 0 = 0 := g.axis_re hm
  have hp := g.horizontal.row_mono hm
  have hu := hp (by norm_num : (0:ℝ) < 8.5)
  have hl := hp (by norm_num : (-8.5:ℝ) < 0)
  rw [hz] at hu hl
  have hu' := he 8.5 (by norm_num)
  have hl' := he (-8.5) (by norm_num)
  rw [abs_of_pos hu] at hu'
  rw [abs_of_neg hl] at hl'
  apply d.middle_band _ hy
  rw [abs_le]
  constructor
  · apply hp.le_iff_le.mp
    rw [g.horizontal.abscissa_spec _ hm]
    linarith only [hl',(abs_le.mp hr).1]
  · apply hp.le_iff_le.mp
    rw [g.horizontal.abscissa_spec _ hm]
    linarith only [hu',(abs_le.mp hr).2]

theorem middle_deriv (hr : |r| ≤ 6) (hy : y ∈ Icc T (T+π)) :
    deriv σ (source σ r y) = deriv (Φ L u c) (source σ r y) := by
  have hs : source σ r y ∈ flat (T-π) (T+2*π) := point_flat.mpr (middle_mem hy)
  have hb := d.middle_source g hi hr hy
  apply Filter.EventuallyEq.deriv_eq
  filter_upwards [(band_open d.p.vert.bottom d.p.vert.top).mem_nhds hb,
    (flat_open _ _).mem_nhds hs] with w hw hw'
  exact d.middle_agrees hi (band_subset _ _ hw) (flat_subset _ _ hw')

theorem middle_slant (hr : |r| ≤ 6) (hy : y ∈ Icc T (T+π)) :
    |(deriv σ (source σ r y)).im| ≤ A*(deriv σ (source σ r y)).re := by
  rw [d.middle_deriv g hi hr hy]
  exact d.basic_slope (band_subset _ _ (d.middle_source g hi hr hy))

theorem middle_anti (hy : y ∈ Icc T (T+π)) :
    StrictAntiOn (fun t => profile σ t y) (Icc (0:ℝ) 6) := by
  apply d.p.solved.profile_antitone d.cert g.horizontal (middle_mem hy)
    (g.axis_re (Ioo_subset_Icc_self (middle_mem hy))) (c := c)
  intro s hs
  have hh : |s| ≤ 6 := by rw [abs_of_pos hs.1]; exact hs.2.le
  rw [d.middle_deriv g hi hh hy]
  exact (base_deriv d.cert d.p (band_subset _ _ (d.middle_source g hi hh hy))).deriv

theorem compatible_profile (hr : |r| ≤ 6) (hy : y ∈ Icc T (T+π)) :
    profile σ r y ∈ Icc (vertical (Φ L u c) 0 y - A*|r|) (vertical (Φ L u c) 0 y) := by
  have hm := middle_mem hy
  have hm' := Ioo_subset_Icc_self hm
  have hz : profile σ 0 y = vertical (Φ L u c) 0 y := by
    have hh := g.horizontal.profile_recover (z := point 0 y) (point_closedFlat.mpr hm')
    rw [g.axis_re hm',point_im,d.middle_agrees hi
      (band_subset _ _ (d.middle_band (by norm_num : |(0:ℝ)| ≤ 8.5) hy))
      (point_closedFlat.mpr hm')] at hh
    exact hh
  have he : profile σ |r| y = profile σ r y := by
    rcases le_total 0 r with ht|ht
    · rw [abs_of_nonneg ht]
    rw [abs_of_nonpos ht,g.horizontal.profile_even g.reflect _ hm']
  rw [← hz,← he]
  have hh : |r| ∈ Icc (0:ℝ) 6 := ⟨abs_nonneg _,hr⟩
  have h₀ : (0:ℝ) ∈ Icc 0 6 := by norm_num
  refine ⟨?_,(d.middle_anti g hi hy).antitoneOn h₀ hh hh.1⟩
  have hq : ‖profile σ |r| y - profile σ 0 y‖ ≤ A * ‖|r|-0‖ := by
    let q := fun t => deriv σ (source σ t y)
    refine (convex_Icc (0:ℝ) 6).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun t => profile σ t y) (f' := fun t => (q t).im/(q t).re) ?_ ?_ h₀ hh
    · exact fun t _ => (g.horizontal.profile_slope t hm).hasDerivAt.hasDerivWithinAt
    · intro t ht
      have hp : 0 < (q t).re := g.positive _ (point_closedFlat.mpr hm')
      rw [Real.norm_eq_abs,abs_div,abs_of_pos hp,div_le_iff₀ hp]
      exact d.middle_slant g hi (by rw [abs_of_nonneg ht.1]; exact ht.2) hy
  rw [Real.norm_eq_abs,sub_zero,Real.norm_eq_abs,abs_abs] at hq
  linarith only [(abs_le.mp hq).1]

theorem zero_profile (hr : |r| ≤ 6) :
    profile σ r T ∈ Ioc (θ L) (θ L + (T - tau u c 0)/1.14) := by
  have hy : T ∈ Icc T (T+π) := ⟨le_rfl,le_add_of_nonneg_right pi_pos.le⟩
  have hb := d.middle_source g hi hr hy
  have hh := band_subset _ _ hb
  have hu := (d.basic_im hh).2.1
  rw [gap,source,point_im] at hu
  rw [profile,d.middle_agrees hi hh (point_closedFlat.mpr (Ioo_subset_Icc_self (middle_mem hy)))]
  refine ⟨(d.p.vert.maps_open d.p.edges hb).1,?_⟩
  rw [← sub_le_iff_le_add']
  exact hu.trans (div_le_div_of_nonneg_right (sub_le_sub_left (d.tau_lower _) _) (by norm_num))

end TetrationEnergy.Single.Band.Data

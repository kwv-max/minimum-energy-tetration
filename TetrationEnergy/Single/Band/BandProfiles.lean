import TetrationEnergy.Single.Band.BandMiddle
import TetrationEnergy.Single.Orbit.OrbitGeometry

/-! The central graph profiles and the common bounds in both tails. -/

set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Band
open Complex Set Weld Warp Fixed
open Fixed.Gluing (period)
open scoped Real

theorem point_sub_period (x T : ℝ) : point x (T+2*π)-period = point x T := by
  apply Complex.ext
  · rw [sub_re,point_re,Gluing.period_re,sub_zero,point_re]
  · rw [sub_im,point_im,period_im,add_sub_cancel_right,point_im]

theorem point_add_period (x T : ℝ) : point x (T-π)+period = point x (T+π) := by
  apply Complex.ext
  · rw [add_re,point_re,Gluing.period_re,add_zero,point_re]
  · rw [add_im,point_im,period_im,point_im]
    ring

theorem GI_above {L : ℝ} {w : ℂ} (h : Certificate L) (hi : |w.im| ≤ 0.73*θ L)
    (hp : 0 < w.im) : (GI L w).im ∈ Ioo 0 (θ L) := by
  obtain ⟨he,hs⟩ := h.G_GI hi
  refine ⟨?_,(abs_lt.mp hs).2⟩
  rcases lt_trichotomy (GI L w).im 0 with hl|hl|hl
  · have hh : |(-GI L w).im| ≤ 2.43 := by rw [neg_im,abs_neg];linarith only [hs,h.theta.2]
    have ht := (h.G_upper_half hh (by rw [neg_im]; exact neg_pos.mpr hl)).1
    rw [G_odd,he,neg_im] at ht
    linarith only [hp,ht]
  · have hj : GI L w = ((GI L w).re:ℂ) := by apply Complex.ext <;> simp [hl]
    rw [hj,h.G_real] at he
    rw [← he,ofReal_im] at hp
    exact False.elim ((lt_irrefl 0) hp)
  exact hl

namespace Data
variable {L c T A t y x : ℝ} {u : Cb} (d : Data L u c T A)
include d

theorem row_re (t : ℝ) (hy : y ∈ Icc (T-π) (T+2*π)) :
    (extended L u c (source (extended L u c) t y)).re = t :=
  d.extension.horizontal.abscissa_spec t hy

theorem source_core (ht : |t| ≤ 5.5) (hy : y ∈ Icc (T-π) (T+2*π)) :
    |abscissa (extended L u c) t y| < 8.5 := by
  let z := source (extended L u c) t y
  have hz : z ∈ Maps.slab T := point_closedFlat.mpr hy
  by_contra! hx
  have hx' : 8.5 ≤ |z.re| := by rwa [show z.re = abscissa (extended L u c) t y from point_re _ _]
  have he := d.outer_re (slab_subset T hz) hx'
  rw [show (extended L u c z).re = t from d.row_re t hy] at he
  exact (not_lt.mpr ht) he

theorem far (ht : 5.5 < |t|) (hy : y ∈ Icc (T-π) (T+2*π)) :
    ((deriv (extended L u c) (source (extended L u c) t y))⁻¹).re ∈ Icc 1.07 1.48 ∧
    Orbit.Inclined (deriv (extended L u c) (source (extended L u c) t y)) := by
  have hz : source (extended L u c) t y ∈ Maps.slab T := point_closedFlat.mpr hy
  have h := (d.regular (slab_subset T hz)).2.2 (by rw [d.row_re t hy];exact ht.le)
  exact ⟨⟨h.2.1.le,h.2.2.1.le⟩,h.2.2.2.le⟩

theorem zero_row (ht : |t| ≤ 5.5) :
    θ L < profile (extended L u c) t T ∧
    Orbit.Inclined (deriv (extended L u c) (source (extended L u c) t T)) := by
  have hx := (d.source_core ht (Ioo_subset_Icc_self (Orbit.h₀ T))).le
  have hm := d.core_mem hx (left_mem_Icc.mpr (le_add_of_nonneg_right Real.pi_pos.le))
  have hb : source (extended L u c) t T ∈ base u c := band_subset _ _ hm
  rw [profile,extended_base L hb,Orbit.Inclined,(extended_base_deriv d.cert d.p hb).deriv]
  exact ⟨(d.p.vert.maps_open d.p.edges hm).1,(d.basic_controlled hb).2.2.2.le⟩

theorem middle_profile (ht : |t| ≤ 5.5) :
    middle L u c T - A*|t| ≤ profile (extended L u c) t (T+π)-2*π ∧
    profile (extended L u c) t (T+π)-2*π ≤ middle L u c T := by
  have hy := Ioo_subset_Icc_self (Orbit.h₁ T)
  have hx := (d.source_core ht hy).le
  have hb : source (extended L u c) t (T+π) ∈ base u c :=
    d.core_base hx (right_mem_Icc.mpr (le_add_of_nonneg_right Real.pi_pos.le))
  have hr := d.row_re t hy
  rw [extended_base L hb] at hr
  rw [profile,extended_base L hb]
  have hh := d.middle_row hx
  unfold source at hr
  rw [hr] at hh
  exact hh

theorem upper_row (hx : |x| ≤ 8.5) :
    (extended L u c (point x (T+2*π))).im - 2*π ∈ Ioo 0 (θ L) := by
  have hz := slab_subset T (show point x (T+2*π) ∈ Maps.slab T from point_closedFlat.mpr (Orbit.h₂ T))
  have hg : 2*π < gap u c (point x (T+2*π)) := by
    rw [gap,point_im,point_re]; linarith only [d.tau_core hx]
  have hi := (d.upper_ready hz hg).2
  rw [point_sub_period] at hi
  have hh := d.core_mem hx (left_mem_Icc.mpr (le_add_of_nonneg_right Real.pi_pos.le))
  have hp := (d.p.vert.maps_open d.p.edges hh).1
  rw [extended_upper L hg,Gluing.up,point_sub_period,add_im,period_im,add_sub_cancel_left]
  apply GI_above d.cert hi
  rw [sub_im,mul_I_im,ofReal_re]
  exact sub_pos.mpr hp

theorem upper_profile (ht : |t| ≤ 5.5) :
    profile (extended L u c) t (T+2*π) - 2*π ∈ Ioo 0 (θ L) :=
  d.upper_row (d.source_core ht (Orbit.h₂ T)).le

end Data
end TetrationEnergy.Single.Band

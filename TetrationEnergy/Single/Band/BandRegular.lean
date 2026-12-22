import TetrationEnergy.Single.Band.BandReady

/-! The formula on the larger open strip is holomorphic, with derivative
having positive real part even on the infinitely many translated seams. -/

set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Band
open Complex Set Weld Fixed
open Fixed.Gluing (period down up controlled)
open scoped Real

def Regular (σ : ℂ → ℂ) (z : ℂ) : Prop :=
  DifferentiableAt ℂ σ z ∧ 0 < (deriv σ z).re ∧
  (5.5 ≤ |(σ z).re| → controlled (deriv σ z))

namespace Data
variable {L c T A : ℝ} {u : Cb} {z : ℂ} (d : Data L u c T A)
include d

theorem single_lower (hz : z ∈ larger T) (hg : gap u c z < 0) (hx : |z.re| ≤ 8.5) :
    extended L u c z = down L (Φ L u c (z+period)) ∧
    HasDerivAt (extended L u c)
      (deriv (down L) (Φ L u c (z+period))*deriv (Φ L u c) (z+period)) z := by
  obtain ⟨hs,hi⟩ := d.lower_ready hz hg hx
  have hh : gap u c (shifted 1 z) ∈ Ico 0 (2*π) := by rwa [shifted_one]
  have hd : DifferentiableAt ℂ ((down L)^[1]) (Φ L u c (shifted 1 z)) := by
    rw [shifted_one,Function.iterate_one]
    exact (d.cert.down_range hi).1.differentiableAt
  simpa only [shifted_one,Function.iterate_one] using
    And.intro (extended_lower L hh) (extended_lower_deriv d.cert d.p hh hd)

theorem regular (hz : z ∈ larger T) : Regular (extended L u c) z := by
  unfold Regular
  rcases le_or_gt (gap u c z) (2*π) with hg|hg
  · rcases le_or_gt 0 (gap u c z) with hl|hl
    · have hb := mem_base.mpr ⟨hl,hg⟩
      have hd := extended_base_deriv d.cert d.p hb
      rw [hd.deriv]
      exact ⟨hd.differentiableAt,(d.basic_controlled hb).1,fun _ => d.basic_controlled hb⟩
    rcases le_total |z.re| 8.5 with hx|hx
    · obtain ⟨hs,hi⟩ := d.lower_ready hz hl hx
      have hb := mem_base.mpr (Ico_subset_Icc_self hs)
      obtain ⟨he,hd⟩ := d.single_lower hz hl hx
      rw [hd.deriv,he,d.phi_deriv hb,← div_eq_mul_inv]
      exact ⟨hd.differentiableAt,d.cert.down_positive hi (d.field_pos hb) (d.field_slope hb),
        fun ht => d.cert.down_controlled hi ht (d.field_range hb) (d.field_slope hb)⟩
    have hs := index_mem (hl.trans Real.two_pi_pos)
    have hb := mem_base.mpr (Ico_subset_Icc_self hs)
    have he := d.lower_entry hb
    have hn := d.lower_count hz hs.2
    have hd := extended_lower_deriv d.cert d.p hs
      (d.cert.down_iterate hx he hn).2.1.differentiableAt
    have hc := d.cert.down_iterate_controlled hx he hn (d.field_range hb) (d.field_slope hb)
    rw [hd.deriv,d.phi_deriv hb,← div_eq_mul_inv]
    exact ⟨hd.differentiableAt,hc.1,fun _ => hc⟩
  obtain ⟨hb,hi⟩ := d.upper_ready hz hg
  have hd := extended_upper_deriv d.cert d.p hg hb hi
  rw [hd.deriv,extended_upper L hg,d.phi_deriv hb,← div_eq_mul_inv]
  exact ⟨hd.differentiableAt,d.cert.up_positive hi (d.field_pos hb) (d.field_slope hb),
    fun ht => d.cert.up_controlled hi ht (d.field_range hb) (d.field_slope hb)⟩

theorem analytic : AnalyticOnNhd ℂ (extended L u c) (larger T) :=
  DifferentiableOn.analyticOnNhd
    (fun _ hz => (d.regular hz).1.differentiableWithinAt) (Warp.flat_open _ _)

theorem outer_re (hz : z ∈ larger T) (hx : 8.5 ≤ |z.re|) :
    5.5 < |(extended L u c z).re| := by
  rcases lt_trichotomy (gap u c z) (2*π) with hg|hg|hg
  · have hs := index_mem hg
    have hb := mem_base.mpr (Ico_subset_Icc_self hs)
    rw [extended_lower L hs]
    exact d.cert.down_outer hx (d.lower_entry hb) (d.lower_count hz hs.2)
  · have hb : z ∈ base u c := by rw [mem_base,hg];exact ⟨Real.two_pi_pos.le,le_rfl⟩
    rw [extended_base L hb]
    linarith only [hx,(d.basic_re hb).2]
  obtain ⟨hb,hi⟩ := d.upper_ready hz hg
  rw [extended_upper L hg]
  exact d.cert.up_outer hi hx (d.upper_entry hb)

end Data
end TetrationEnergy.Single.Band

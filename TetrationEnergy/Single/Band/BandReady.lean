import TetrationEnergy.Single.Band.BandField
import TetrationEnergy.Single.Geometry.MapsSeam

/-! Admissibility of the arguments of the transition functions. -/

set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Band
open Complex Set Weld Fixed
open Fixed.Gluing (period steps)
open scoped Real

def larger (T : ℝ) := Warp.flat (T-π-0.01) (T+2*π+0.01)

theorem slab_subset (T : ℝ) : Maps.slab T ⊆ larger T :=
  fun _ hz => ⟨by linarith only [hz.1],by linarith only [hz.2]⟩

namespace Data
variable {L c T A : ℝ} {u : Cb} {z : ℂ} (d : Data L u c T A)
include d

theorem upper_ready (hz : z ∈ larger T) (hg : 2*π < gap u c z) :
    z-period ∈ base u c ∧ |(Φ L u c (z-period) - (θ L : ℂ)*I).im| ≤ 0.73*θ L := by
  have hh : gap u c (z-period) ≤ T+0.01-tau u c 0 := by
    rw [gap_sub,gap]
    linarith only [hz.2,d.tau_lower z.re]
  have hb : z-period ∈ base u c := by
    rw [mem_base]
    exact ⟨by rw [gap_sub]; linarith only [hg],
      by linarith only [hh,d.upper_height,Real.pi_gt_three]⟩
  refine ⟨hb,?_⟩
  obtain ⟨hi,hu,-⟩ := d.basic_im hb
  rw [sub_im,mul_I_im,ofReal_re,abs_of_nonneg (sub_nonneg.mpr hi.1)]
  exact hu.trans ((div_le_iff₀ (by norm_num : (0:ℝ) < 1.14)).mpr (hh.trans d.above.le))

theorem lower_ready (hz : z ∈ larger T) (hg : gap u c z < 0) (hx : |z.re| ≤ 8.5) :
    gap u c (z+period) ∈ Ico 0 (2*π) ∧ Φ L u c (z+period) - period ∈ Gluing.region := by
  have hh : gap u c (z+period) ∈ Ico 0 (2*π) := by
    rw [gap_add]
    exact ⟨by unfold gap;linarith only [hz.1,d.tau_core hx,Real.pi_pos],
      by linarith only [hg]⟩
  have hb := mem_base.mpr (Ico_subset_Icc_self hh)
  refine ⟨hh,?_⟩
  rcases le_total |(Φ L u c (z+period)).re| 3 with hr|hr
  · left
    have ht := (d.basic_re hb).2
    rw [add_re,Gluing.period_re,add_zero] at ht
    have hw : |z.re| ≤ 4.2 := by linarith only [hr,ht]
    obtain ⟨hi,_,hv⟩ := d.basic_im hb
    rw [gap_add,gap,le_div_iff₀ (by norm_num : (0 : ℝ) < 1.14)] at hv
    rw [sub_im,period_im,abs_of_nonpos (sub_nonpos.mpr hi.2)]
    linarith only [d.below,hv,hz.1,d.tau_upper z.re,mul_le_mul_of_nonneg_left hw d.A_range.1]
  · right
    rwa [sub_re,Gluing.period_re,sub_zero]

theorem lower_count {n : ℕ} (hz : z ∈ larger T)
    (hn : gap u c (shifted n z) < 2*π) : (n : ℝ) ≤ steps |z.re| := by
  rw [gap_shifted,gap] at hn
  have hp := mul_le_mul_of_nonneg_left Real.pi_gt_d2.le (Nat.cast_nonneg (α := ℝ) n)
  unfold steps
  linarith only [hn,hp,hz.1,d.tau_upper z.re,d.height,Real.pi_lt_d4,abs_nonneg z.re,
    mul_le_mul_of_nonneg_right d.A_range.2 (abs_nonneg z.re)]

theorem lower_entry {n : ℕ} (hb : shifted n z ∈ base u c) :
    |z.re|/1.41 ≤ |(Φ L u c (shifted n z)).re| := by
  have hh := (d.basic_re hb).2
  rw [shifted_re] at hh
  rw [div_le_iff₀ (by norm_num : (0:ℝ) < 1.41)]
  linarith only [hh,abs_nonneg (Φ L u c (shifted n z)).re]

theorem upper_entry (hb : z-period ∈ base u c) : |z.re|/1.41 ≤ |(Φ L u c (z-period)).re| := by
  have hh := (d.basic_re hb).2
  rw [sub_re,Gluing.period_re,sub_zero] at hh
  rw [div_le_iff₀ (by norm_num : (0:ℝ) < 1.41)]
  linarith only [hh,abs_nonneg (Φ L u c (z-period)).re]

end Data
end TetrationEnergy.Single.Band

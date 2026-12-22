import TetrationEnergy.Single.Band.BandData

/-! Bounds on the derivative of the basic chart including its edges. -/

set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Band
open Complex Set Weld Fixed
open Warp (closedBand upper)
open scoped Real

def field (L : ℝ) (u : Cb) (c : ℝ) (z : ℂ) :=
  exp (Warp.translate c (planeH L (h₀ L) 1 u) z)

namespace Data
variable {L c T A : ℝ} {u : Cb} {z : ℂ} (d : Data L u c T A)
include d

theorem field_cont : Continuous (field L u c) :=
  ((planeH_cont d.cert d.p.solved.1 (h₀ L) 1).comp
    (continuous_id.sub continuous_const)).cexp

theorem field_bounds (hz : z ∈ base u c) :
    1.14 ≤ (field L u c z).re ∧ ‖field L u c z‖ ≤ 1.40 ∧
      |(field L u c z).im| ≤ A*(field L u c z).re := by
  let S := {w | 1.14 ≤ (field L u c w).re ∧ ‖field L u c w‖ ≤ 1.40 ∧
    |(field L u c w).im| ≤ A*(field L u c w).re}
  have hc : IsClosed S := (isClosed_le continuous_const (continuous_re.comp d.field_cont)).inter
    ((isClosed_le d.field_cont.norm continuous_const).inter
      (isClosed_le (continuous_im.comp d.field_cont).abs
        (continuous_const.mul (continuous_re.comp d.field_cont))))
  refine closure_minimal ?_ hc (Warp.closedBand_subset_closure d.p.vert.ordered hz)
  intro w hw
  have hm := d.p.vert.maps_open d.p.edges hw
  have hb := d.bounds _ hm
  have he : χ L u c (Φ L u c w) = w := d.p.vert.chi_closed_left d.p.edges
    (Warp.band_subset _ _ hw)
  rw [d.p.inverse_deriv _ hm,he] at hb
  exact hb

theorem phi_deriv (hz : z ∈ base u c) : deriv (Φ L u c) z = (field L u c z)⁻¹ := by
  rw [(base_deriv d.cert d.p hz).deriv,field,Warp.translate,Warp.translate,vector,exp_neg]

theorem field_pos (hz : z ∈ base u c) : 0 < (field L u c z).re :=
  lt_of_lt_of_le (by norm_num) (d.field_bounds hz).1

theorem field_range (hz : z ∈ base u c) :
    1.12 ≤ (field L u c z).re ∧ (field L u c z).re ≤ 1.41 :=
  ⟨le_trans (by norm_num) (d.field_bounds hz).1,
    (re_le_norm _).trans ((d.field_bounds hz).2.1.trans (by norm_num))⟩

theorem field_slope (hz : z ∈ base u c) :
    |(field L u c z).im| ≤ 0.1*(field L u c z).re :=
  (d.field_bounds hz).2.2.trans (mul_le_mul_of_nonneg_right
    (d.A_range.2.trans (by norm_num)) (d.field_pos hz).le)

theorem basic_controlled (hz : z ∈ base u c) : Gluing.controlled (deriv (Φ L u c) z) := by
  rw [d.phi_deriv hz,← one_div]
  exact Gluing.transport (d.field_range hz) (d.field_slope hz) (by norm_num)

theorem basic_slope (hz : z ∈ base u c) :
    |(deriv (Φ L u c) z).im| ≤ A*(deriv (Φ L u c) z).re := by
  have hp := normSq_pos.mpr (Warp.ne_of_re (d.field_pos hz))
  rw [d.phi_deriv hz,inv_re,inv_im,abs_div,abs_neg,abs_of_pos hp,← mul_div_assoc]
  exact div_le_div_of_nonneg_right (d.field_bounds hz).2.2 hp.le

end Data
end TetrationEnergy.Single.Band

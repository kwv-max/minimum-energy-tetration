import TetrationEnergy.Single.Range.Rows
import TetrationEnergy.Single.Range.Geometry
import TetrationEnergy.Single.Range.Recover

/-! # Uniform convergence for a continuum of real bases

There is no admissibility, tail, chart or regularity assumption beyond
the range of the base in the final theorems. The constants in the error
bounds can depend on the fixed base.
-/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single
open Set Filter Real Fixed

namespace RangeProof
variable {x y z L : ℝ} {p : Row}

def Covered (x y : ℝ) :=
  ∀ t ∈ Icc x y, ∃ p : Row, p.OK ∧ t ∈ Icc p.t p.T

theorem Row.OK.cover (v : p.OK) : Covered p.t p.T :=
  fun _ ht => ⟨p,v,ht⟩

theorem Covered.join (h : Covered x y) (k : Covered y z) : Covered x z := by
  intro t ht
  rcases le_total t y with hh|hh
  · exact h t ⟨ht.1,hh⟩
  · exact k t ⟨hh,ht.2⟩

theorem covered_angles : Covered 1.08646 1.33724 :=
  ((row0_ok.cover.join row1_ok.cover).join (row2_ok.cover.join row3_ok.cover)).join
    (((row4_ok.cover.join row5_ok.cover).join (row6_ok.cover.join row7_ok.cover)).join
      ((row8_ok.cover.join row9_ok.cover).join (row10_ok.cover.join row11_ok.cover)))

theorem results_of_angle (h : Certificate L) (ht : θ L ∈ Icc 1.08646 1.33724) : Results L := by
  obtain ⟨p,hp,hθ⟩ := covered_angles (θ L) ht
  obtain ⟨u,c,o⟩ := Weld.outside_exists h
  obtain ⟨s,q,he⟩ := geometry_of_row hp h hθ o
  exact results o s q he

end RangeProof

theorem single_order_log_interval {L : ℝ} (hl : log 2 ≤ L) (hu : L ≤ 1) : Results L := by
  have h := certificate_interval hl hu
  have ha := theta_strictMonoOn.monotoneOn Fixed.two.root.supercritical h.root.supercritical hl
  have hb := theta_strictMonoOn.monotoneOn h.root.supercritical Fixed.e.root.supercritical hu
  exact RangeProof.results_of_angle h
    ⟨(le_trans (by norm_num) two_bracket.theta.lo).trans ha,
      (hb.trans e_bracket.theta.hi).trans (by norm_num)⟩

/-- All the conclusions of the single-order theorem, for each real base in [2,e]. -/
theorem single_order_interval {a : ℝ} (hl : 2 ≤ a) (hu : a ≤ exp 1) : Results (log a) :=
  single_order_log_interval (log_le_log (by norm_num) hl)
    ((log_le_iff_le_exp (lt_of_lt_of_le (by norm_num) hl)).mpr hu)

/-- The original sequence of minimizers normalized at the left endpoint. -/
theorem minimumAt_uniform_interval {a : ℝ} (hl : 2 ≤ a) (hu : a ≤ exp 1) :
    TendstoUniformlyOn (minimumAt (log a))
      (fun x => deriv (kneser (log a)) 0 / deriv (kneser (log a)) x)
        atTop (Icc 0 1) :=
  (single_order_interval hl hu).convergence

end TetrationEnergy.Single

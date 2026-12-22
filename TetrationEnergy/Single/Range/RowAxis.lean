import TetrationEnergy.Single.Range.Row
import TetrationEnergy.Single.Range.Drift
import TetrationEnergy.Single.Axis.AxisHeight

/-!
# Rational certificates for the axis comparisons

A single pair of rational enclosures of π is used throughout the row.
All exponential arguments are in [0, 0.6] after rewriting the two
negative exponentials in the lower-strip integral as reciprocals.
-/

set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.RangeProof
open Real Set Fixed Weld

/-- Numerical tests for a complete axis row. Only the printed rational
entries and the degree-eleven exponential polynomial occur in these tests. -/
structure AxisOK (p : Row) : Prop where
  angle : 0 ≤ p.t ∧ p.T ≤ 3.1415926535
  slant : 0 ≤ p.A ∧ p.A ≤ 0.098
  ceiling : p.h + p.A*p.ang + 0.00000001 ≤ p.hiA
  rate : 0 < p.rate
  jump : p.j ≤ p.rate*(2*3.1415926535)
  drift : 0 < p.drift
  rise : p.drift*(36*3.1415926536) ≤ p.t^2
  height : 0 ≤ p.hL ∧ p.hL ≤ p.hU ∧ p.hU ≤ 0.8
  width : 0 ≤ 2*p.TL-p.hU ∧ 2*p.TL-p.hL ≤ 3.1415926535
  loArg : 0 ≤ p.l ∧ p.l ≤ 0.6
  hiArg : 0 ≤ p.hiA ∧ p.hiA ≤ 0.6
  rateArg : p.rate*3.1415926536 ≤ 0.6
  driftArg : p.drift*3.1415926536 ≤ 0.6
  capPos : 0 < ePoly (p.drift*p.hU) - 0.00000000001
  dLowArg : p.l+p.drift*p.hL ≤ 0.6
  dHighArg : p.hiA+p.rate*p.hU ≤ 0.6
  floorArg : 0 ≤ p.l-p.rate*(2*p.TU-p.hL) ∧ p.l-p.rate*(2*p.TU-p.hL) ≤ 0.6
  hLow : (ePoly (p.rate*3.1415926536)+0.00000000001-1)/p.rate + p.hL <
    (ePoly p.l-0.00000000001)*3.1415926535
  hHigh : (1/(ePoly (p.drift*p.hU)-0.00000000001) -
    1/(ePoly (p.drift*3.1415926536)+0.00000000001))/p.drift <
    (ePoly p.l-0.00000000001)*(3.1415926535-p.T)
  tLow : (ePoly (p.rate*(2*p.TL-p.hL))+0.00000000001-1)/p.rate + p.hL <
    (ePoly p.l-0.00000000001)*(2*p.t)
  tHigh : (ePoly p.hiA+0.00000000001)*(2*p.T) < 2*p.TU-p.rate*p.hU^2/2
  dLow : p.dL ≤ ePoly (p.l+p.drift*p.hL)-0.00000000001
  dHigh : ePoly (p.hiA+p.rate*p.hU)+0.00000000001 ≤ p.dU
  floor : p.floor ≤ ePoly (p.l-p.rate*(2*p.TU-p.hL))-0.00000000001

namespace AxisOK
variable {L : ℝ} {p : Row} {u : Cb}

private theorem exp_pi {c : ℝ} (hc : 0 ≤ c) (ht : c*3.1415926536 ≤ 0.6) :
    exp (c*π) ≤ ePoly (c*3.1415926536) + 0.00000000001 :=
  (exp_le_exp.mpr (mul_le_mul_of_nonneg_left Fixed.Box.pi.hi hc)).trans
    (exp_upper (mul_nonneg hc (by norm_num)) ht le_rfl)

private theorem cap (v : AxisOK p) :
    Axis.bottomCap p.drift p.hU ≤
      (1/(ePoly (p.drift*p.hU)-0.00000000001) -
        1/(ePoly (p.drift*3.1415926536)+0.00000000001))/p.drift := by
  have hh := v.height.1.trans v.height.2.1
  have hl := exp_lower (mul_nonneg v.drift.le hh)
    ((mul_le_mul_of_nonneg_left (v.height.2.2.trans (by norm_num : (0.8:ℝ) ≤ 3.1415926536))
      v.drift.le).trans v.driftArg) le_rfl
  have hu := exp_pi v.drift.le v.driftArg
  rw [Axis.bottomCap,if_neg v.drift.ne',neg_mul,neg_mul,exp_neg,exp_neg,← one_div,← one_div]
  exact div_le_div_of_nonneg_right (sub_le_sub (one_div_le_one_div_of_le v.capPos hl)
    (one_div_le_one_div_of_le (exp_pos _) hu)) v.drift.le

theorem valid (v : AxisOK p) (ht : θ L ∈ Icc p.t p.T) : Axis.Valid L p.axis := by
  have hd := v.drift.le
  have hr := v.rate.le
  have hh := v.height.1.trans v.height.2.1
  have hl := exp_lower v.loArg.1 v.loArg.2 le_rfl
  have hu := exp_upper v.hiArg.1 v.hiArg.2 le_rfl
  have hw : 0 ≤ 2*p.TL-p.hL := by linarith only [v.height.2.1,v.width.1]
  have hq : 2*p.TL-p.hL ≤ 3.1415926536 := v.width.2.trans (by norm_num)
  have ht' := exp_upper (mul_nonneg hr hw)
    ((mul_le_mul_of_nonneg_left hq hr).trans v.rateArg) le_rfl
  refine ⟨v.rate,hd,v.height,⟨v.width.1,v.width.2.trans Fixed.Box.pi.lo⟩,?_,?_,?_,?_,?_,?_,?_⟩
  · exact lt_of_le_of_lt
      (add_le_add (div_le_div_of_nonneg_right
        (sub_le_sub (exp_pi hr v.rateArg) le_rfl) hr) le_rfl)
      (v.hLow.trans_le (mul_le_mul hl Fixed.Box.pi.lo (by norm_num) (exp_pos _).le))
  · exact v.cap.trans_lt (v.hHigh.trans_le (mul_le_mul hl
      (sub_le_sub Fixed.Box.pi.lo ht.2) (sub_nonneg.mpr v.angle.2) (exp_pos _).le))
  · exact lt_of_le_of_lt
      (add_le_add (div_le_div_of_nonneg_right (sub_le_sub ht' le_rfl) hr) le_rfl)
      (v.tLow.trans_le (mul_le_mul hl (mul_le_mul_of_nonneg_left ht.1 (by norm_num))
        (mul_nonneg (by norm_num) v.angle.1) (exp_pos _).le))
  · exact (mul_le_mul hu (mul_le_mul_of_nonneg_left ht.2 (by norm_num))
      (mul_nonneg (by norm_num) (v.angle.1.trans ht.1)) ((exp_pos _).le.trans hu)).trans_lt v.tHigh
  · exact exp_lower (add_nonneg v.loArg.1 (mul_nonneg hd v.height.1)) v.dLowArg v.dLow
  · exact exp_upper (add_nonneg v.hiArg.1 (mul_nonneg hr hh)) v.dHighArg v.dHigh
  · exact exp_lower v.floorArg.1 v.floorArg.2 v.floor

theorem run (v : AxisOK p) (h : Inputs L p.l p.h p.ang p.j p.dj)
    (ht : θ L ∈ Icc p.t p.T) (hu : Solves outer L (h₀ L) 1 u)
    (hs : Slant p.A u) (hst : Steep 1.14 u) :
    Axis.Control p.axis (axial L u) ∧ Axis.Valid L p.axis := by
  have hc : p.drift ≤ θ L^2/(36*π) := by
    rw [le_div_iff₀ (by positivity)]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left Fixed.Box.pi.hi
      (by norm_num : (0:ℝ) ≤ 36)) v.drift.le).trans
        (v.rise.trans (pow_le_pow_left₀ v.angle.1 ht.1 2))
  have hp := profile_of_le h.cert hu hs v.slant.2 hst hc
  refine ⟨Axis.Profile.control hp h.height.1 ?_ ?_,v.valid ht⟩
  · exact (add_le_add (add_le_add h.height.2
      (mul_le_mul_of_nonneg_left h.angle v.slant.1)) le_rfl).trans v.ceiling
  · exact h.jump.trans (v.jump.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left Fixed.Box.pi.lo (by norm_num)) v.rate.le))

end AxisOK
end TetrationEnergy.Single.RangeProof

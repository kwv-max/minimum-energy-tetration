import TetrationEnergy.Single.Range.RowInput
import TetrationEnergy.Single.Range.RowAxis
import TetrationEnergy.Single.Range.RowStrip
import TetrationEnergy.Single.Range.RowClear

/-! The remaining real comparisons are precisely the conditions for
the band and the lower middle row. -/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.RangeProof

structure CoreOK (p : Row) : Prop where
  core : p.hU + p.A*8.5 + 0.01 < p.TL
  height : p.hU + 0.54 < p.TL
  top : p.TU - p.hL < 0.89*1.14
  above : p.TU + 0.01 - p.hL < 0.73*p.t*1.14
  below : 3.1415926536 + p.hU + p.A*4.2 - p.TL + 0.01 < 2.43*1.14
  sum_pos : 0 < p.floor + p.dU
  floor_pos : 0 < p.floor
  middle : (3.1415926536 - 2.43 + p.A * 5.5)*(p.floor+p.dU) ≤ 2*p.t*p.floor

structure Row.OK (p : Row) : Prop where
  endpoints : ∃ v w : Node, v.OK ∧ w.OK ∧ InputOK p v w
  axis : AxisOK p
  strip : StripOK p
  clearance : ClearOK p
  core : CoreOK p

end TetrationEnergy.Single.RangeProof

import TetrationEnergy.Single.Range.Row
import TetrationEnergy.Single.General.CertificateInterval

/-! Endpoint enclosures for the angular panels. Each witness is
checked with the Taylor bounds used for the two original angles. -/

set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.RangeProof
open Set Real Fixed
open private TetrationEnergy.Single.Fixed.end_poly
  TetrationEnergy.Single.Fixed.sPoly TetrationEnergy.Single.Fixed.cPoly
  from TetrationEnergy.Single.Fixed.FixedBounds

/-- Sine, cosine, θ cot θ, its exponential, and log(θ/sin θ). -/
structure Node where
  x : ℝ
  sl : ℝ
  sh : ℝ
  cl : ℝ
  ch : ℝ
  ql : ℝ
  qh : ℝ
  rl : ℝ
  rh : ℝ
  el : ℝ
  eh : ℝ

structure Node.OK (v : Node) : Prop where
  xlo : 1 ≤ v.x
  xhi : v.x ≤ 1.34
  spos : 0 < v.sl
  cpos : 0 < v.cl
  sinlo : v.sl ≤ TetrationEnergy.Single.Fixed.sPoly v.x - 0.00000000002
  sinhi : TetrationEnergy.Single.Fixed.sPoly v.x + 0.00000000002 ≤ v.sh
  coslo : v.cl ≤ TetrationEnergy.Single.Fixed.cPoly v.x - 0.00000000002
  coshi : TetrationEnergy.Single.Fixed.cPoly v.x + 0.00000000002 ≤ v.ch
  qpos : 0 < v.ql
  qlo : v.ql ≤ v.x * v.cl / v.sh
  qhi : v.x * v.ch / v.sl ≤ v.qh
  qend : v.qh ≤ 0.6
  rpos : 0 < v.rl
  rlo : v.rl ≤ ePoly v.ql - 0.00000000001
  rhi : ePoly v.qh + 0.00000000001 ≤ v.rh
  epos : 0 < v.el
  etop : v.el ≤ 0.6
  enonneg : 0 ≤ v.eh
  eend : v.eh ≤ 0.6
  elo : ePoly v.el + 0.00000000001 ≤ v.x / v.sh
  ehi : v.x / v.sl ≤ ePoly v.eh - 0.00000000001

namespace Node.OK
variable {v : Node} (h : v.OK)
include h

theorem pos : 0 < v.x := zero_lt_one.trans_le h.xlo

theorem half : v.x ≤ π/2 := by linarith only [h.xhi, pi_gt_three]

theorem trig : Fixed.End v.x v.sl v.sh v.cl v.ch :=
  TetrationEnergy.Single.Fixed.end_poly h.pos h.xhi h.spos h.cpos
    h.sinlo h.sinhi h.coslo h.coshi

theorem radial : Box (exp (v.x*cos v.x/sin v.x)) v.rl v.rh := by
  have hb := (((Box.point h.pos).mul h.trig.cosine).div h.trig.sine).enclose
    h.qpos h.qlo h.qhi
  exact ⟨h.rpos,
    (exp_lower h.qpos.le (hb.lo.trans (hb.hi.trans h.qend)) h.rlo).trans (exp_le_exp.mpr hb.lo),
    (exp_le_exp.mpr hb.hi).trans (exp_upper (hb.positive.le.trans hb.hi) h.qend h.rhi)⟩

theorem logratio : Box (log (v.x / sin v.x)) v.el v.eh :=
  ((Box.point h.pos).div h.trig.sine).logBound h.epos h.etop h.enonneg h.eend h.elo h.ehi

end Node.OK
end TetrationEnergy.Single.RangeProof

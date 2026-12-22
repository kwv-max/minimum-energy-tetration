import TetrationEnergy.Single.Range.Row
import TetrationEnergy.Single.Seams.SignWeldAxis

open private TetrationEnergy.Single.Weld.bootstrap from TetrationEnergy.Single.Welding.WeldBootstrap
open private TetrationEnergy.Single.Weld.Outside.pole_derivs from TetrationEnergy.Single.Seams.SignWeldBounds
open private TetrationEnergy.Single.Contour.conformal_lower from TetrationEnergy.Single.Contour.ContourScalars

/-!
# A uniform two-step strip estimate

The first step improves the speed supplied by the exterior box. The second
bounds the strip and supplies the common slope for the pole estimates.
All checks specific to an angular interval are rational inequalities.
-/

set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.RangeProof
open Set Real Fixed Weld

structure StripOK (p : Row) : Prop where
  -- First pass, with the exterior lower speed 0.98.
  A0_nonneg : 0 ≤ p.A0
  angle0 : p.ang + 3.1416*p.dj/(6*0.98) ≤ p.B0
  slope0 : p.B0 ≤ p.A0*(1-p.B0^2/2)
  cos0_pos : 0 < 1-p.B0^2/2
  lower0 : p.low0 ≤ p.l-p.j/2-p.A0*(p.j/3.1415)
  low0_nonneg : 0 ≤ p.low0
  low0_le : p.low0 ≤ 0.6
  speed0 : p.steep/(1-p.B0^2/2) ≤ ePoly p.low0 - 0.00000000001
  -- Second pass and the full strip.
  steep_pos : 0 < p.steep
  A_nonneg : 0 ≤ p.A
  angle : p.ang + 3.1416*p.dj/(6*p.steep) ≤ p.B
  slope : p.B ≤ p.A*(1-p.B^2/2)
  cos_pos : 0 < 1-p.B^2/2
  lower : p.low ≤ p.l-p.j/2-p.A*(p.j/3.1415)
  upper : p.h+p.j/2+p.A*(p.ang+p.j/3.1415) ≤ p.high
  low_nonneg : 0 ≤ p.low
  low_le : p.low ≤ 0.6
  speed : 1.14/(1-p.B^2/2) ≤ ePoly p.low - 0.00000000001
  B_le : p.B ≤ 0.132
  high_nonneg : 0 ≤ p.high
  high_le : p.high ≤ 0.6
  speed_upper : ePoly p.high + 0.00000000001 ≤ 1.40
  -- Conformal radius and tilt on the pole line.
  ratio_lower : 1 ≤ 2*p.ratio
  ratio_upper : 3.1415926535 ≤ p.ratio*(2*3.1415926535-p.T)
  tilt_upper : p.ratio*(p.T/2) ≤ p.tilt
  tilt_cos : 0 ≤ 1-p.tilt^2/2
  radius_pos : 0 < p.radius
  radius_bound : p.radius*p.ratio ≤ 2*(1-p.tilt^2/2)
  S_nonneg : 0 ≤ p.S
  S_bound : 1-(1-p.tilt^2/2)^2 ≤ p.S^2
  -- Center and oscillation of the real part, then the derivative bounds.
  ar_bound : p.A*p.j/3.14159 ≤ p.ar
  br_bound : p.A*(p.ang+p.j/3.14159) ≤ p.br
  q_bound : p.br+p.j/2*p.ratio ≤ p.q
  center_nonneg : 0 ≤ p.h+p.q
  center_le : p.h+p.q ≤ 0.6
  M_bound : ePoly (p.h+p.q) + 0.00000000001 ≤ p.M
  om_bound : (p.br+p.ar+p.j)/2 ≤ p.om
  om_nonneg : 0 ≤ p.om
  second : p.M*(4/3.14159*p.om)/p.radius ≤ 2*p.r
  third : p.M*(8/3.14159*p.om + (4/3.14159*p.om)*(2*p.S) +
    (4/3.14159*p.om)^2)/p.radius^2 ≤ 6*p.s
  imaginary : p.A*p.M ≤ 5.5*p.r

namespace StripOK
variable {L c : ℝ} {p : Row} {u : Weld.Cb}

private theorem pole (v : StripOK p) (h : Fixed.Inputs L p.l p.h p.ang p.j p.dj)
    (ht : θ L ∈ Icc p.t p.T) (o : Weld.Outside L u c) (ha : Slant p.A u) :
    PoleDerivs L u c p.M (2*p.r) (6*p.s) := by
  have hr : 0 ≤ p.ratio := by linarith only [v.ratio_lower]
  have hratio : π/D L ≤ p.ratio := by
    rw [div_le_iff₀ (Contour.D_pos h.cert),D]
    linarith only [v.ratio_upper, mul_le_mul_of_nonneg_left ht.2 hr,
      mul_nonneg (sub_nonneg.mpr v.ratio_lower) (sub_nonneg.mpr Fixed.Box.pi.lo)]
  have htilt : p.ratio*(θ L/2) ≤ p.tilt :=
    (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ht.2 zero_le_two) hr).trans
      v.tilt_upper
  have hc := TetrationEnergy.Single.Contour.conformal_lower h.cert hratio htilt v.tilt_cos
    v.radius_pos.le v.radius_bound v.S_nonneg v.S_bound
  have hm : exp (h₀ L+p.q) ≤ p.M :=
    (exp_le_exp.mpr (add_le_add_left h.height.2 _)).trans
      (exp_upper v.center_nonneg v.center_le v.M_bound)
  exact TetrationEnergy.Single.Weld.Outside.pole_derivs o h.cert ha v.A_nonneg
    h.angle h.jump v.ar_bound v.br_bound hratio v.q_bound hm v.om_bound v.om_nonneg hc
    v.radius_pos v.second v.third

theorem run (v : StripOK p) (h : Fixed.Inputs L p.l p.h p.ang p.j p.dj)
    (ht : Fixed.θ L ∈ Set.Icc p.t p.T) (o : Weld.Outside L u c) :
    Weld.Slant p.A u ∧ Weld.Steep 1.14 u ∧
    Weld.StripBounds L u c p.low p.high p.B p.A 1.14 1.40 p.M (2*p.r) (6*p.s) ∧
    Contour.AxisBounds (Weld.χ L u c) (Weld.d₀ L u c) p.r p.s := by
  have first := TetrationEnergy.Single.Weld.bootstrap h o.solved (a := 0.98)
    o.solved.1.re_exp_ge (by norm_num) v.A0_nonneg v.angle0 v.slope0 v.cos0_pos
    v.lower0 le_rfl le_rfl (exp_lower v.low0_nonneg v.low0_le v.speed0)
  have hs := exp_lower v.low_nonneg v.low_le v.speed
  have second := TetrationEnergy.Single.Weld.bootstrap h o.solved first.steep
    v.steep_pos v.A_nonneg v.angle v.slope v.cos_pos v.lower le_rfl v.upper hs
  have strip := o.strip_bounds h.cert second.lower second.upper second.angle v.B_le
    v.A_nonneg v.slope ((div_le_iff₀ v.cos_pos).mp hs)
    (exp_upper v.high_nonneg v.high_le v.speed_upper) (v.pole h ht o second.slant)
  exact ⟨second.slant, second.steep, strip,
    o.axis_bounds h.cert strip v.A_nonneg v.imaginary le_rfl le_rfl⟩

end StripOK
end TetrationEnergy.Single.RangeProof

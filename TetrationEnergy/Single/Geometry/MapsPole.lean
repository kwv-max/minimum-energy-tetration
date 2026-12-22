import TetrationEnergy.Single.Geometry.MapsInterior

/-!
# Removal of the exterior pole

The exterior map in the reciprocal coordinate is Z(q). Its denominator
has one simple zero at q = 0. Cancelling with the divided difference gives
a formula for the regularized exterior U throughout a neighborhood of 0,
including its positive real value there.
-/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Maps
open Set Filter Topology Metric Real Warp
open Complex (I)
open scoped ComplexConjugate
variable {L T : ℝ} {σ : ℂ → ℂ} {q : ℂ}

def Z (L T : ℝ) (σ : ℂ → ℂ) := (Fixed.J₀ L ∘ σ) ∘ liftZ T

def num (L T : ℝ) (σ : ℂ → ℂ) (q : ℂ) :=
  Fixed.P L + conj (Fixed.P L) * Complex.exp (σ (liftZ T q))
def den (T : ℝ) (σ : ℂ → ℂ) (q : ℂ) := 1 + Complex.exp (σ (liftZ T q))

def capacity (L T : ℝ) (σ : ℂ → ℂ) : ℝ :=
  Fixed.Y L * ((deriv σ (π*I))⁻¹).re / sin T

def U (L T : ℝ) (σ : ℂ → ℂ) :=
  fill T (a T * conj (Fixed.P L)) (b T * Fixed.P L)
    (fun q => num L T σ q / dslope (den T σ) 0 q)

theorem U_eventually (L : ℝ) (σ : ℂ → ℂ) (hq : q ∈ away T) :
    U L T σ =ᶠ[𝓝 q] (fun q => num L T σ q / dslope (den T σ) 0 q) :=
  fill_eventually _ _ _ hq

namespace Extension
variable (e : Extension L T σ)
include e

theorem capacity_pos : 0 < capacity L T σ :=
  div_pos (mul_pos (by linarith [e.certificate.Y_range.1])
    (inverse_pos (e.positive _ (slabZ (pole_mem e.angle))))) (sin_pos_of_mem_Ioo e.angle)

theorem expZ_analytic (hq : q ∈ away T) :
    AnalyticAt ℂ (fun v => Complex.exp (σ (liftZ T v))) q :=
  ((e.analytic _ (slabZ (liftZ_away e.angle hq))).comp (liftZ_analytic e.angle hq)).cexp'

theorem den_analytic (hq : q ∈ away T) : AnalyticAt ℂ (den T σ) q :=
  analyticAt_const.add (e.expZ_analytic hq)

theorem den_zero : den T σ 0 = 0 := by
  simp [den, liftZ_zero e.angle, e.pole]

theorem den_deriv :
    deriv (den T σ) 0 = 2 * I * sin T * deriv σ (π*I) := by
  have hd := (e.analytic _ (slabZ (liftZ_away e.angle (zero_away T)))).differentiableAt
  have hz := (liftZ_analytic e.angle (zero_away T)).differentiableAt
  have h : HasDerivAt (den T σ)
      (Complex.exp (σ (liftZ T 0)) * (deriv σ (liftZ T 0) * deriv (liftZ T) 0)) 0 :=
    (hd.hasDerivAt.comp 0 hz.hasDerivAt).cexp.const_add 1
  rw [h.deriv, liftZ_deriv e.angle (zero_away _), logParam_deriv_zero e.angle,
    liftZ_zero e.angle, e.pole, Complex.exp_pi_mul_I]
  ring

theorem simple_pole : deriv (den T σ) 0 ≠ 0 := by
  rw [e.den_deriv]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero)
    (Complex.ofReal_ne_zero.mpr (sin_pos_of_mem_Ioo e.angle).ne'))
    (e.deriv_ne (slabZ (pole_mem e.angle)))

theorem U_analytic_zero : AnalyticAt ℂ (U L T σ) 0 := by
  have hn : AnalyticAt ℂ (num L T σ) 0 :=
    analyticAt_const.add (analyticAt_const.mul (e.expZ_analytic (zero_away _)))
  have hd := Corner.analyticAt_dslope (e.den_analytic (zero_away _))
  exact (hn.div hd (by rw [dslope_same]; exact e.simple_pole)).congr
    (U_eventually L σ (zero_away _)).symm

theorem U_zero : U L T σ 0 = (capacity L T σ : ℂ) := by
  have hi : (((deriv σ (π*I))⁻¹).re : ℂ) = (deriv σ (π*I))⁻¹ := by
    rw [← e.deriv_pole_real, ← Complex.ofReal_inv, Complex.ofReal_re]
  have hn : num L T σ 0 = 2 * I * Fixed.Y L := by
    rw [num, liftZ_zero e.angle, e.pole, Complex.exp_pi_mul_I, Fixed.conjP_eq, Fixed.P_eq]
    ring
  rw [(U_eventually L σ (zero_away _)).eq_of_nhds, dslope_same, e.den_deriv, hn,
    capacity, Complex.ofReal_div, Complex.ofReal_mul, hi]
  have h := e.deriv_ne (slabZ (pole_mem e.angle))
  have hs := Complex.ofReal_ne_zero.mpr (sin_pos_of_mem_Ioo e.angle).ne'
  field_simp

/-- The divided difference agrees with q times the unregularized chart
on every finite open germ off the pole. -/
theorem U_eventually_eq (hq : q ∈ away T) (hn : q ≠ 0) (hd : den T σ q ≠ 0) :
    U L T σ =ᶠ[𝓝 q] (fun z => z * Z L T σ z) := by
  filter_upwards [U_eventually L σ hq, continuousAt_id.eventually_ne hn,
    (e.den_analytic hq).continuousAt.eventually_ne hd] with z hu hz hd'
  change z ≠ 0 at hz
  rw [hu, dslope_of_ne _ hz, slope_def_field, e.den_zero, sub_zero, sub_zero, div_div_eq_mul_div]
  rw [Z, Function.comp_apply, Function.comp_apply, Fixed.coordinate_eq L hd']
  unfold den num
  rw [mul_div_assoc', mul_comm]

end Extension

namespace Ordered
variable (g : Ordered L T σ)
include g

theorem U_eq (hq : q ∈ away T) (hn : q ≠ 0) : U L T σ q = q * Z L T σ q :=
  (g.U_eventually_eq hq hn (mt (g.liftZ_pole hq).mp hn)).eq_of_nhds

theorem U_chart (hq : q ∈ away T) (hn : q ≠ 0) :
    U L T σ q = q * Fixed.J₀ L (σ (liftZ T q)) := g.U_eq hq hn

end Ordered
end TetrationEnergy.Single.Maps

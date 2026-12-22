import TetrationEnergy.Single.Estimates.ArcChange
import TetrationEnergy.Single.ExteriorDisk
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-! Boundary mass and the real quadratic form on the strip. These identities
are independent of the holomorphic origin of the boundary values. -/

set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Arc
open MeasureTheory Real Set Strip Welding
open Complex (I)
open scoped ComplexConjugate

variable {T : ℝ} {F G : ℂ → ℂ}

def mass (F G : ℂ → ℂ) (z : ℂ) := ‖F z‖^2 + ‖G z‖^2

def form (F G : ℂ → ℂ) (z : ℂ) := ‖F z‖^2 - (conj (F z) * G z).re

/-- Bottom arc first, then top arc with interchanged fields. -/
def angularForm (T : ℝ) (F G : ℂ → ℂ) : ℝ :=
  (∫ t in T..(2*π-T), weighted T (form F G) t) +
  (∫ t in (-T)..T, weighted T (form G F) t)

theorem weighted_periodic (T : ℝ) (P : ℂ → ℝ) :
    Function.Periodic (weighted T P) (2*π) := by
  intro t
  rw [weighted,weighted,show -(t + 2*π) = -t - 2*π by ring,(periodic_circleMap 0 1).sub_eq]

theorem split_circle {P : ℂ → ℝ}
    (hi : IntervalIntegrable (weighted T P) volume 0 (2*π)) :
    (∫ t in T..(2*π-T), weighted T P t) + (∫ t in (-T)..T, weighted T P t) =
      ∫ t in (0:ℝ)..2*π, weighted T P t := by
  have hp := weighted_periodic T P
  have hj := hp.intervalIntegrable₀ (by positivity) hi
  rw [add_comm,intervalIntegral.integral_add_adjacent_intervals (hj _ _) (hj _ _),
    show 2*π-T = -T+2*π by ring,hp.intervalIntegral_add_eq _ 0,zero_add]

theorem form_cross (F G : ℂ → ℂ) (z : ℂ) :
    form F G z = Complex.normSq (F z) - cross (F z) (G z) := by
  simp [form,cross,Complex.normSq_eq_norm_sq]

theorem size_pointwise (T : ℝ) (F G : ℂ → ℂ) :
    physicalSize (F ∘ chi T) (G ∘ chi T) = fun x : ℝ =>
      mass F G (chi T x) + mass F G (chi T ((x:ℂ) + π * I)) := by
  funext x
  simp [physicalSize,sizeAt,traceMass,trace,mass,Complex.normSq_eq_norm_sq,add_assoc]

theorem form_pointwise (T : ℝ) (F G : ℂ → ℂ) :
    physicalForm (F ∘ chi T) (G ∘ chi T) = fun x : ℝ =>
      form F G (chi T x) + form G F (chi T ((x:ℂ) + π * I)) := by
  funext x
  simp only [physicalForm,formAt,traceEnergy,trace,Function.comp_apply,Complex.ofReal_zero,
    zero_mul,add_zero,form_cross]
  ring

theorem integral_size (hT : T ∈ Ioo 0 π)
    (hi : IntervalIntegrable (weighted T (mass F G)) volume 0 (2*π)) :
    (∫ x, physicalSize (F ∘ chi T) (G ∘ chi T) x) =
      2 * sin T * ∫ t in (0:ℝ)..2*π, weighted T (mass F G) t := by
  have h := (weighted_periodic T (mass F G)).intervalIntegrable₀ (by positivity) hi
  obtain ⟨hl,el⟩ := left hT (mass F G)
  obtain ⟨hr,er⟩ := right hT (mass F G)
  rw [size_pointwise, integral_add (hl.mpr (h _ _)) (hr.mpr (h _ _)),el,er,← mul_add,
    split_circle hi]

theorem integral_form (hT : T ∈ Ioo 0 π)
    (hl : IntervalIntegrable (weighted T (form F G)) volume T (2*π-T))
    (hr : IntervalIntegrable (weighted T (form G F)) volume (-T) T) :
    (∫ x, physicalForm (F ∘ chi T) (G ∘ chi T) x) = 2 * sin T * angularForm T F G := by
  obtain ⟨il,el⟩ := left hT (form F G)
  obtain ⟨ir,er⟩ := right hT (form G F)
  rw [form_pointwise,integral_add (il.mpr hl) (ir.mpr hr),el,er,← mul_add,angularForm]

theorem form_integrable (hT : T ∈ Ioo 0 π) (hF : Strip.Regular (F ∘ chi T))
    (hG : Strip.Regular (G ∘ chi T)) :
    IntervalIntegrable (weighted T (form F G)) volume T (2*π-T) ∧
    IntervalIntegrable (weighted T (form G F)) volume (-T) T := by
  have hl := hF.trace_inL12 (left_mem_Icc.mpr pi_pos.le)
  have hb := hG.trace_inL12 (left_mem_Icc.mpr pi_pos.le)
  have hc := hF.trace_inL12 (right_mem_Icc.mpr pi_pos.le)
  have hr := hG.trace_inL12 (right_mem_Icc.mpr pi_pos.le)
  constructor
  · apply (left hT _).1.mp
    simpa only [trace,Function.comp_apply,Complex.ofReal_zero,zero_mul,add_zero,
      form_cross] using (hl.normSq.sub (hl.cross hb)).physical
  · apply (right hT _).1.mp
    simpa only [trace,Function.comp_apply,form_cross] using
      (hr.normSq.sub (hr.cross hc)).physical

theorem size_scale (F G : ℂ → ℂ) (c : ℝ) :
    physicalSize (fun z => (c:ℂ) * F z) (fun z => (c:ℂ) * G z) =
      fun x => c^2 * physicalSize F G x := by
  funext x
  simp only [physicalSize,sizeAt,traceMass,trace,Complex.normSq_mul,
    Complex.normSq_ofReal,mul_add,pow_two]

private theorem cross_scale (c : ℝ) (z w : ℂ) :
    cross ((c:ℂ)*z) ((c:ℂ)*w) = c^2 * cross z w := by
  simp [cross]
  ring

theorem form_scale (F G : ℂ → ℂ) (c : ℝ) :
    physicalForm (fun z => (c:ℂ) * F z) (fun z => (c:ℂ) * G z) =
      fun x => c^2 * physicalForm F G x := by
  funext x
  simp only [physicalForm,formAt,traceEnergy,trace,Complex.normSq_mul,
    Complex.normSq_ofReal,cross_scale,mul_add,mul_sub,pow_two]

end TetrationEnergy.Single.Arc

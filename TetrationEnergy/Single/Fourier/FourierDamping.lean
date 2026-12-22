import TetrationEnergy.Single.Fourier.FourierBridge

/-!
The analytic multiplier η(z) = 1 / (1 - i exp z) suppresses the right end.
On reflected traces it halves both the boundary mass and the boundary form.
-/
set_option autoImplicit false
noncomputable section

namespace TetrationEnergy.Single.Strip

open Filter MeasureTheory Real Set Welding
open Complex (I normSq)
open scoped ComplexConjugate

def eta (z : ℂ) : ℂ := (1 - I * Complex.exp z)⁻¹

def damp (F : ℂ → ℂ) (z : ℂ) : ℂ := eta z * F z

def weight (x : ℝ) : ℝ := (1 + (Real.exp x)^2)⁻¹

variable {F G : ℂ → ℂ} {z : ℂ}

theorem denominator_sq (z : ℂ) :
    ‖1 - I * Complex.exp z‖^2 =
      1 + 2 * Real.exp z.re * Real.sin z.im + Real.exp z.re ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_sub, Complex.normSq_one,
    Complex.normSq_eq_norm_sq, norm_mul, Complex.norm_I, Complex.norm_exp]
  simp [Complex.exp_im]
  ring

theorem denominator_lower (hz : z ∈ closedStrip) :
    1 ≤ ‖1 - I * Complex.exp z‖ ∧ Real.exp z.re ≤ ‖1 - I * Complex.exp z‖ := by
  have hs : 0 ≤ 2 * Real.exp z.re * Real.sin z.im :=
    mul_nonneg (by positivity) (Real.sin_nonneg_of_nonneg_of_le_pi hz.1 hz.2)
  have he := denominator_sq z
  have hn := norm_nonneg (1 - I * Complex.exp z)
  constructor <;> nlinarith [Real.exp_pos z.re, sq_nonneg (Real.exp z.re)]

theorem denominator_ne_zero (hz : z ∈ closedStrip) : 1 - I * Complex.exp z ≠ 0 :=
  norm_pos_iff.mp (zero_lt_one.trans_le (denominator_lower hz).1)

theorem norm_eta_le_one (hz : z ∈ closedStrip) : ‖eta z‖ ≤ 1 := by
  rw [eta, norm_inv]
  exact inv_le_one_of_one_le₀ (denominator_lower hz).1

theorem norm_eta_le_exp (hz : z ∈ closedStrip) : ‖eta z‖ ≤ Real.exp (-z.re) := by
  rw [eta, norm_inv, Real.exp_neg]
  exact inv_anti₀ (Real.exp_pos _) (denominator_lower hz).2

theorem Regular.damp (h : Regular F) : Regular (Strip.damp F) := by
  have hc : ContinuousOn eta closedStrip :=
    ContinuousOn.inv₀ (by fun_prop) (fun _ hz => denominator_ne_zero hz)
  have hd : DifferentiableOn ℂ eta openStrip :=
    DifferentiableOn.inv (by fun_prop) (fun _ hz => denominator_ne_zero ⟨hz.1.le, hz.2.le⟩)
  exact h.bounded_mul hc hd zero_le_one (fun _ => norm_eta_le_one)

theorem normSq_eta_trace {y : ℝ} (hy : y = 0 ∨ y = π) (x : ℝ) :
    normSq (eta ((x:ℂ) + y * I)) = weight x := by
  rw [eta, Complex.normSq_inv, Complex.normSq_eq_norm_sq, denominator_sq]
  rcases hy with rfl | rfl <;> simp [weight]

theorem weight_add_reflected (x : ℝ) : weight x + weight (-x) = 1 := by
  rw [weight, weight, Real.exp_neg]
  have h : 0 < Real.exp x := Real.exp_pos _
  field_simp
  ring

private theorem cross_mul (a z w : ℂ) :
    cross (a * z) (a * w) = normSq a * cross z w := by
  simp only [cross, Complex.normSq_apply, Complex.mul_re, Complex.mul_im]
  ring

theorem size_damp (F G : ℂ → ℂ) (x : ℝ) :
    physicalSize (damp F) (damp G) x = weight x * physicalSize F G x := by
  simp only [physicalSize, sizeAt, traceMass, trace, damp, Complex.normSq_mul,
    normSq_eta_trace (Or.inl rfl : (0:ℝ) = 0 ∨ 0 = π),
    normSq_eta_trace (Or.inr rfl : π = 0 ∨ π = π), mul_add]

theorem form_damp (F G : ℂ → ℂ) (x : ℝ) :
    physicalForm (damp F) (damp G) x = weight x * physicalForm F G x := by
  simp only [physicalForm, formAt, traceEnergy, trace, damp, Complex.normSq_mul, cross_mul,
    normSq_eta_trace (Or.inl rfl : (0:ℝ) = 0 ∨ 0 = π),
    normSq_eta_trace (Or.inr rfl : π = 0 ∨ π = π), mul_add, mul_sub]

/-- Only the two boundary conjugation laws are used for halving. -/
structure Reflects (F : ℂ → ℂ) : Prop where
  bottom : ∀ x, trace F 0 (-x) = conj (trace F 0 x)
  top : ∀ x, trace F π (-x) = conj (trace F π x)

private theorem cross_conj (z w : ℂ) : cross (conj z) (conj w) = cross z w := by
  simp [cross]

theorem size_even (rF : Reflects F) (rG : Reflects G) (x : ℝ) :
    physicalSize F G (-x) = physicalSize F G x := by
  simp only [physicalSize, sizeAt, traceMass, rF.bottom, rG.bottom, rF.top, rG.top,
    Complex.normSq_conj]

theorem form_even (rF : Reflects F) (rG : Reflects G) (x : ℝ) :
    physicalForm F G (-x) = physicalForm F G x := by
  simp only [physicalForm, formAt, traceEnergy, rF.bottom, rG.bottom, rF.top, rG.top,
    Complex.normSq_conj, cross_conj]

private theorem integral_half {p q : ℝ → ℝ} (he : ∀ x, p (-x) = p x)
    (hd : ∀ x, q x = weight x * p x) (hi : Integrable q) :
    (∫ x, q x) = (∫ x, p x) / 2 := by
  have hp : p = fun x => q x + q (-x) := by
    funext x
    rw [hd x, hd (-x), he, ← add_mul, weight_add_reflected, one_mul]
  rw [hp, integral_add hi hi.comp_neg, integral_neg_eq_self]
  ring

theorem integral_size_damp (hF : Regular F) (hG : Regular G)
    (rF : Reflects F) (rG : Reflects G) :
    (∫ x, physicalSize (damp F) (damp G) x) = (∫ x, physicalSize F G x) / 2 := by
  have hz := left_mem_Icc.mpr pi_pos.le
  have ht := right_mem_Icc.mpr pi_pos.le
  exact integral_half (size_even rF rG) (size_damp F G)
    (parseval_size (hF.damp.trace_inL12 hz) (hG.damp.trace_inL12 hz)
      (hF.damp.trace_inL12 ht) (hG.damp.trace_inL12 ht)).physical

theorem integral_form_damp (hF : Regular F) (hG : Regular G)
    (rF : Reflects F) (rG : Reflects G) :
    (∫ x, physicalForm (damp F) (damp G) x) = (∫ x, physicalForm F G x) / 2 := by
  have hz := left_mem_Icc.mpr pi_pos.le
  have ht := right_mem_Icc.mpr pi_pos.le
  exact integral_half (form_even rF rG) (form_damp F G)
    (parseval_form (hF.damp.trace_inL12 hz) (hG.damp.trace_inL12 hz)
      (hF.damp.trace_inL12 ht) (hG.damp.trace_inL12 ht)).physical

/-- The mode estimate with the two undamped boundary integrals and only
the physical shift errors of the damped pair. -/
theorem modeBounds_damped {u δ m C N S M : ℝ} (hF : Regular F) (hG : Regular G)
    (rF : Reflects F) (rG : Reflects G) (hd : δ ∈ Icc 0 π)
    (hm : 2 * m * N^2 ≤ ∫ x, physicalSize F G x)
    (he : (∫ x, physicalForm F G x) ≤ 2 * C * N * S)
    (hε : (∫ x, physicalError u δ (damp F) (damp G) x) ≤
      m / 144008 * N^2 + C * (S + M)^2) : ModeBounds u δ m C N S M := by
  refine modeBounds hF.damp hG.damp hd ?_ ?_ hε
  · rw [integral_size_damp hF hG rF rG]
    linarith
  · rw [integral_form_damp hF hG rF rG]
    linarith

end TetrationEnergy.Single.Strip

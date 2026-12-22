import TetrationEnergy.Single.Fourier.FourierPlancherel
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
Horizontal Fourier transport on the strip of height π. A rectangular
contour is closed at ±R. Uniform exponential decay makes both vertical
sides tend to zero, including when a horizontal side lies on the boundary.
-/
set_option autoImplicit false
noncomputable section

namespace TetrationEnergy.Single.Strip

open Filter MeasureTheory Real Set
open Complex (I)
open scoped Topology Interval

def closedStrip : Set ℂ := {z | z.im ∈ Icc (0 : ℝ) π}

def openStrip : Set ℂ := {z | z.im ∈ Ioo (0 : ℝ) π}

def trace (F : ℂ → ℂ) (y x : ℝ) : ℂ := F ((x:ℂ) + y * I)

@[simp] theorem trace_zero (F : ℂ → ℂ) (x : ℝ) : trace F 0 x = F x := by
  simp [trace]

/-- The constants may depend on the individual strip function. -/
structure Regular (F : ℂ → ℂ) : Prop where
  cont : ContinuousOn F closedStrip
  diff : DifferentiableOn ℂ F openStrip
  decay : ∃ a C : ℝ, 0 < a ∧ 0 ≤ C ∧
    ∀ z ∈ closedStrip, ‖F z‖ ≤ C * Real.exp (-a * |z.re|)

variable {F : ℂ → ℂ} {y : ℝ}

theorem ofReal_add_mul_I_mem (x : ℝ) (hy : y ∈ Icc 0 π) :
    (x:ℂ) + y * I ∈ closedStrip := by
  simpa [closedStrip] using hy

/-- It suffices to impose the exponential estimate near the two ends. -/
theorem Regular.of_eventual (hc : ContinuousOn F closedStrip)
    (hd : DifferentiableOn ℂ F openStrip) {a C R : ℝ} (ha : 0 < a)
    (h : ∀ z ∈ closedStrip, R ≤ |z.re| → ‖F z‖ ≤ C * Real.exp (-a * |z.re|)) :
    Regular F := by
  let K := Icc (-R) R ×ℂ Icc (0:ℝ) π
  have hk : IsCompact K := isCompact_Icc.reProdIm isCompact_Icc
  have hK : K ⊆ closedStrip := fun _ hz => hz.2
  have hcont : ContinuousOn (fun z => ‖F z‖ / Real.exp (-a * |z.re|)) K :=
    (hc.mono hK).norm.div (by fun_prop) (fun z _ => (Real.exp_pos _).ne')
  obtain ⟨B, hb⟩ := hk.exists_bound_of_continuousOn hcont
  refine ⟨hc, hd, a, max 0 (max B C), ha, le_max_left _ _, ?_⟩
  intro z hz
  rw [← div_le_iff₀ (Real.exp_pos _)]
  by_cases ht : R ≤ |z.re|
  · exact ((div_le_iff₀ (Real.exp_pos _)).mpr (h z hz ht)).trans
      ((le_max_right _ _).trans (le_max_right _ _))
  · have hzK : z ∈ K := ⟨abs_le.mp (le_of_not_ge ht), hz⟩
    exact (le_abs_self _).trans ((hb z hzK).trans
      ((le_max_left _ _).trans (le_max_right _ _)))

theorem Regular.continuous_trace (h : Regular F) (hy : y ∈ Icc 0 π) :
    Continuous (trace F y) :=
  h.cont.comp_continuous (by fun_prop) (fun x => ofReal_add_mul_I_mem x hy)

private theorem integrable_exp_abs {a : ℝ} (ha : 0 < a) :
    Integrable (fun x : ℝ => Real.exp (-a * |x|)) := by
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0:ℝ))]
  apply IntegrableOn.union
  · refine (integrableOn_exp_mul_Iic ha 0).congr_fun ?_ measurableSet_Iic
    intro x hx
    simp [abs_of_nonpos (mem_Iic.mp hx)]
  · refine (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr ha) 0).congr_fun ?_ measurableSet_Ioi
    intro x hx
    simp [abs_of_pos (mem_Ioi.mp hx)]

theorem Regular.trace_inL12 (h : Regular F) (hy : y ∈ Icc 0 π) : InL12 (trace F y) := by
  obtain ⟨a, C, ha, hC, hdec⟩ := h.decay
  have hb (x : ℝ) : ‖trace F y x‖ ≤ C * Real.exp (-a * |x|) := by
    simpa [trace] using hdec _ (ofReal_add_mul_I_mem x hy)
  have hct := h.continuous_trace hy
  have hi := ((integrable_exp_abs ha).const_mul C).mono'
    hct.aestronglyMeasurable (ae_of_all _ hb)
  refine ⟨hi, (memLp_two_iff_integrable_sq_norm hct.aestronglyMeasurable).mpr ?_⟩
  refine (hi.norm.const_mul C).mono' (hct.norm.pow 2 |>.aestronglyMeasurable) ?_
  filter_upwards with x
  rw [Real.norm_of_nonneg (sq_nonneg _), pow_two]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  refine (hb x).trans (mul_le_of_le_one_right hC ?_)
  rw [Real.exp_le_one_iff]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha.le) (abs_nonneg _)

private def vertical (F : ℂ → ℂ) (y x : ℝ) :=
  ∫ t : ℝ in (0:ℝ)..y, F ((x:ℂ) + t * I)

private theorem vertical_tendsto (h : Regular F) (hy : y ∈ Icc 0 π)
    (x : ℝ → ℝ) (hx : Tendsto (fun R => |x R|) atTop atTop) :
    Tendsto (fun R => vertical F y (x R)) atTop (𝓝 0) := by
  obtain ⟨a, C, ha, _, hdec⟩ := h.decay
  have ht : Tendsto (fun R => C * Real.exp (-a * |x R|) * |y - 0|) atTop (𝓝 0) := by
    simpa only [Function.comp_def, neg_mul, mul_zero, zero_mul] using
      ((Real.tendsto_exp_neg_atTop_nhds_zero.comp (hx.const_mul_atTop ha)).const_mul C).mul_const
        |y - 0|
  refine squeeze_zero_norm (fun R => intervalIntegral.norm_integral_le_of_norm_le_const ?_) ht
  intro t ht'
  rw [uIoc_of_le hy.1] at ht'
  have htπ : t ∈ Icc 0 π := ⟨ht'.1.le, ht'.2.trans hy.2⟩
  simpa using hdec _ (ofReal_add_mul_I_mem (x R) htπ)

private theorem rectangle_eq (h : Regular F) (hy : y ∈ Icc 0 π) (R : ℝ) :
    (∫ x : ℝ in -R..R, trace F 0 x) - (∫ x : ℝ in -R..R, trace F y x) +
      I • vertical F y R - I • vertical F y (-R) = 0 := by
  apply Complex.integral_boundary_rect_eq_zero_of_continuousOn_of_differentiableOn F
    ⟨-R, 0⟩ ⟨R, y⟩
  · apply h.cont.mono
    intro z hz
    have hm : z.im ∈ uIcc 0 y := hz.2
    rw [uIcc_of_le hy.1] at hm
    exact ⟨hm.1, hm.2.trans hy.2⟩
  · apply h.diff.mono
    intro z hz
    have hm : z.im ∈ Ioo (min 0 y) (max 0 y) := hz.2
    rw [min_eq_left hy.1, max_eq_right hy.1] at hm
    exact ⟨hm.1, hm.2.trans_le hy.2⟩

theorem Regular.integral_trace_eq (h : Regular F) (hy : y ∈ Icc 0 π) :
    (∫ x, trace F 0 x) = ∫ x, trace F y x := by
  have hhor (t : ℝ) (ht : t ∈ Icc 0 π) :
      Tendsto (fun R : ℝ => ∫ x in -R..R, trace F t x)
        atTop (𝓝 (∫ x, trace F t x)) :=
    intervalIntegral_tendsto_integral (h.trace_inL12 ht).integrable
      tendsto_neg_atTop_atBot tendsto_id
  have habs : Tendsto (fun x : ℝ => |x|) atTop atTop :=
    tendsto_atTop_mono le_abs_self tendsto_id
  have hp := vertical_tendsto h hy (fun x => x) habs
  have hn := vertical_tendsto h hy (fun x => -x) (by simpa only [abs_neg] using habs)
  have ht := (((hhor 0 (left_mem_Icc.mpr pi_pos.le)).sub (hhor y hy)).add
    (hp.const_smul I)).sub (hn.const_smul I)
  have hz := tendsto_nhds_unique ht (tendsto_const_nhds.congr fun R => (rectangle_eq h hy R).symm)
  simpa [sub_eq_zero] using hz

/-- Closed-strip bounded multipliers preserve all the hypotheses. -/
theorem Regular.bounded_mul (h : Regular F) {m : ℂ → ℂ}
    (hc : ContinuousOn m closedStrip) (hd : DifferentiableOn ℂ m openStrip)
    {B : ℝ} (hB : 0 ≤ B) (hb : ∀ z ∈ closedStrip, ‖m z‖ ≤ B) :
    Regular (fun z => m z * F z) := by
  obtain ⟨a, C, ha, hC, hdec⟩ := h.decay
  refine ⟨hc.mul h.cont, hd.mul h.diff, a, B * C, ha, mul_nonneg hB hC, ?_⟩
  intro z hz
  rw [norm_mul, mul_assoc]
  exact mul_le_mul (hb z hz) (hdec z hz) (norm_nonneg _) hB

private theorem modulate (h : Regular F) (s : ℝ) :
    Regular (fun z => Complex.exp (-(s:ℂ) * z * I) * F z) := by
  apply h.bounded_mul (m := fun z => Complex.exp (-(s:ℂ) * z * I))
    (B := Real.exp (|s| * π)) (by fun_prop) (by fun_prop) (Real.exp_pos _).le
  intro z hz
  simp only [Complex.norm_exp, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.mul_im, Complex.neg_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, mul_zero, mul_one, add_zero, zero_sub, neg_mul, neg_neg,
    Real.exp_le_exp]
  exact mul_le_mul (le_abs_self s) hz.2 hz.1 (abs_nonneg _)

private theorem kernel_at_height (x y s : ℝ) :
    Complex.exp (-(s:ℂ) * ((x:ℂ) + y * I) * I) =
      (↑(Real.exp (y * s)) : ℂ) * Complex.exp (-(s:ℂ) * x * I) := by
  rw [Complex.ofReal_exp, ← Complex.exp_add, Complex.ofReal_mul]
  congr 1
  rw [mul_add, add_mul, mul_assoc _ (_ * I), mul_assoc _ I I, Complex.I_mul_I]
  ring

/-- Fourier transform on any horizontal line, in angular frequency. -/
theorem Regular.transform_trace (h : Regular F) (hy : y ∈ Icc 0 π) (s : ℝ) :
    transform (trace F y) s = Real.exp (-y * s) * transform (trace F 0) s := by
  have he := (modulate h s).integral_trace_eq hy
  simp only [trace, Complex.ofReal_zero, zero_mul, add_zero,
    kernel_at_height, mul_assoc (↑(Real.exp (y*s)) : ℂ), integral_const_mul] at he
  simp only [transform, trace, Complex.ofReal_zero, zero_mul, add_zero]
  rw [he, neg_mul y s, Real.exp_neg, Complex.ofReal_inv (Real.exp (y*s))]
  have hn : (↑(Real.exp (y*s)) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'
  rw [mul_left_comm (↑(Real.exp (y*s)) : ℂ)⁻¹, inv_mul_cancel_left₀ hn]

/-- A horizontal L² bound uniform in the height, obtained before taking any limits. -/
theorem Regular.trace_normSq_le (h : Regular F) (hy : y ∈ Icc 0 π) :
    (∫ x, Complex.normSq (trace F y x)) ≤
      (∫ x, Complex.normSq (trace F 0 x)) + ∫ x, Complex.normSq (trace F π x) := by
  have hπ := right_mem_Icc.mpr pi_pos.le
  have py := (h.trace_inL12 hy).normSq
  have pb := (h.trace_inL12 (left_mem_Icc.mpr pi_pos.le)).normSq
  have pt := (h.trace_inL12 hπ).normSq
  rw [← py.equality, ← pb.equality, ← pt.equality, ← integral_add pb.frequency pt.frequency]
  apply integral_mono py.frequency (pb.frequency.add pt.frequency)
  intro s
  dsimp only [Pi.add_apply]
  rw [h.transform_trace hy, h.transform_trace hπ, Complex.normSq_mul, Complex.normSq_ofReal,
    Complex.normSq_mul, Complex.normSq_ofReal]
  rcases le_total 0 s with hs | hs
  · have hb : Real.exp (-y * s) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hy.1) hs)
    have hb' := mul_le_mul hb hb (Real.exp_pos _).le zero_le_one
    rw [one_mul] at hb'
    exact (mul_le_of_le_one_left (Complex.normSq_nonneg _) hb').trans
      (le_add_of_nonneg_right (mul_nonneg (by positivity) (Complex.normSq_nonneg _)))
  · have ht : Real.exp (-y * s) ≤ Real.exp (-π * s) := Real.exp_le_exp.mpr
      (mul_le_mul_of_nonpos_right (neg_le_neg hy.2) hs)
    exact (mul_le_mul_of_nonneg_right
      (mul_le_mul ht ht (Real.exp_pos _).le (Real.exp_pos _).le)
      (Complex.normSq_nonneg _)).trans (le_add_of_nonneg_left (Complex.normSq_nonneg _))

end TetrationEnergy.Single.Strip

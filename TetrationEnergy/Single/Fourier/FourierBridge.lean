import TetrationEnergy.Single.Fourier.FourierStrip
import TetrationEnergy.Single.Boundary

/-!
Physical strip traces and shift defects give exactly the integral data
used in the four-mode estimate. No Fourier-side hypotheses are needed.
-/
set_option autoImplicit false
noncomputable section

namespace TetrationEnergy.Single.Strip

open Filter MeasureTheory Real Set Welding
open Complex (I)
open scoped Topology

def delta (u δ : ℝ) : ℂ := (u:ℂ) + δ * I

def leftError (u δ : ℝ) (F G : ℂ → ℂ) (x : ℝ) : ℂ :=
  trace G 0 x - Complex.exp (-delta u δ) * F ((x:ℂ) + delta u δ)

def rightError (u δ : ℝ) (F G : ℂ → ℂ) (x : ℝ) : ℂ :=
  trace F π x - Complex.exp (delta u δ) * G ((x:ℂ) + π * I - delta u δ)

def physicalError (u δ : ℝ) (F G : ℂ → ℂ) (x : ℝ) : ℝ :=
  Complex.normSq (leftError u δ F G x) + Complex.normSq (rightError u δ F G x)

variable {F G : ℂ → ℂ} {u δ y : ℝ}

theorem shift_eq_exp (u δ s : ℝ) :
    shift u δ s = Complex.exp ((I * s - 1) * delta u δ) := by
  apply Complex.ext
  · simp [shift, Complex.exp_re, delta]
    congr 2 <;> ring
  · simp [shift, Complex.exp_im, delta]
    congr 2 <;> ring

theorem delta_neg (u δ : ℝ) : delta (-u) (-δ) = -delta u δ := by
  simp [delta, add_comm]

theorem shift_neg (u δ s : ℝ) : shift (-u) (-δ) s = (shift u δ s)⁻¹ := by
  rw [shift_eq_exp, shift_eq_exp, delta_neg, mul_neg, Complex.exp_neg]

/-- A translated horizontal trace, including the Jacobian factor. -/
def shifted (F : ℂ → ℂ) (y u δ x : ℝ) : ℂ :=
  Complex.exp (-delta u δ) * F ((x:ℂ) + y * I + delta u δ)

theorem shifted_eq (F : ℂ → ℂ) (y u δ : ℝ) :
    shifted F y u δ =
      fun x => Complex.exp (-delta u δ) * trace F (y + δ) (x + u) := by
  funext x
  unfold shifted trace delta
  rw [Complex.ofReal_add, Complex.ofReal_add]
  congr 2
  ring

theorem Regular.shifted_inL12 (h : Regular F) (hyδ : y + δ ∈ Icc 0 π) (u : ℝ) :
    InL12 (shifted F y u δ) := by
  rw [shifted_eq]
  exact ((h.trace_inL12 hyδ).translate u).const_mul _

theorem Regular.transform_shifted (h : Regular F)
    (hy : y ∈ Icc 0 π) (hyδ : y + δ ∈ Icc 0 π) (u s : ℝ) :
    transform (shifted F y u δ) s = shift u δ s * transform (trace F y) s := by
  rw [shifted_eq, transform_const_mul, transform_translate, h.transform_trace hyδ,
    h.transform_trace hy, shift_eq_exp, Complex.ofReal_exp, Complex.ofReal_exp]
  simp only [← mul_assoc, ← Complex.exp_add]
  congr 2
  unfold delta
  push_cast
  ring_nf
  simp [Complex.I_sq]
  ring

/-- The multiplier can be unbounded on the frequency line. Its product
with the actual trace is in L² because it is itself a shifted transform. -/
theorem Regular.shift_memLp (h : Regular F)
    (hy : y ∈ Icc 0 π) (hyδ : y + δ ∈ Icc 0 π) (u : ℝ) :
    MemLp (fun s => shift u δ s * transform (trace F y) s) 2 := by
  simp_rw [← h.transform_shifted hy hyδ u]
  exact (h.shifted_inL12 hyδ u).memLp_transform

theorem leftError_eq (u δ : ℝ) (F G : ℂ → ℂ) :
    leftError u δ F G = fun x => trace G 0 x - shifted F 0 u δ x := by
  funext x
  simp [leftError, shifted]

theorem rightError_eq (u δ : ℝ) (F G : ℂ → ℂ) :
    rightError u δ F G = fun x => trace F π x - shifted G π (-u) (-δ) x := by
  funext x
  simp [rightError, shifted, delta_neg, sub_eq_add_neg]

private theorem top_sub (hd : δ ∈ Icc 0 π) : π + -δ ∈ Icc 0 π :=
  ⟨by linarith [hd.2], by linarith [hd.1]⟩

theorem leftError_inL12 (hF : Regular F) (hG : Regular G) (hd : δ ∈ Icc 0 π) (u : ℝ) :
    InL12 (leftError u δ F G) := by
  rw [leftError_eq]
  exact (hG.trace_inL12 (left_mem_Icc.mpr pi_pos.le)).sub
    (hF.shifted_inL12 (by simpa using hd) u)

theorem rightError_inL12 (hF : Regular F) (hG : Regular G) (hd : δ ∈ Icc 0 π) (u : ℝ) :
    InL12 (rightError u δ F G) := by
  rw [rightError_eq]
  exact (hF.trace_inL12 (right_mem_Icc.mpr pi_pos.le)).sub
    (hG.shifted_inL12 (top_sub hd) (-u))

theorem transform_leftError (hF : Regular F) (hG : Regular G) (hd : δ ∈ Icc 0 π) (u s : ℝ) :
    transform (leftError u δ F G) s =
      transform (trace G 0) s - shift u δ s * transform (trace F 0) s := by
  have hz := left_mem_Icc.mpr pi_pos.le
  have hδ : 0 + δ ∈ Icc 0 π := by simpa using hd
  rw [leftError_eq, transform_sub (hG.trace_inL12 hz).integrable
    (hF.shifted_inL12 hδ u).integrable, hF.transform_shifted hz hδ]

theorem transform_rightError (hF : Regular F) (hG : Regular G) (hd : δ ∈ Icc 0 π) (u s : ℝ) :
    transform (rightError u δ F G) s =
      transform (trace F π) s - (shift u δ s)⁻¹ * transform (trace G π) s := by
  have ht := right_mem_Icc.mpr pi_pos.le
  rw [rightError_eq, transform_sub (hF.trace_inL12 ht).integrable
    (hG.shifted_inL12 (top_sub hd) (-u)).integrable, hG.transform_shifted ht (top_sub hd),
    shift_neg]

variable {l b c r : ℝ → ℂ}

theorem parseval_size (hl : InL12 l) (hb : InL12 b) (hc : InL12 c) (hr : InL12 r) :
    Parseval (sizeAt l b c r) (sizeAt (transform l) (transform b) (transform c) (transform r)) :=
  ((hl.normSq.add hb.normSq).add hc.normSq).add hr.normSq

theorem parseval_form (hl : InL12 l) (hb : InL12 b) (hc : InL12 c) (hr : InL12 r) :
    Parseval (formAt l b c r) (formAt (transform l) (transform b) (transform c) (transform r)) :=
  ((hl.normSq.add hr.normSq).sub (hl.cross hb)).sub (hr.cross hc)

theorem parseval_error (hF : Regular F) (hG : Regular G) (hd : δ ∈ Icc 0 π) (u : ℝ) :
    Parseval (physicalError u δ F G)
      (errorAt u δ (transform (trace F 0)) (transform (trace G 0))
        (transform (trace F π)) (transform (trace G π))) := by
  have hp := (leftError_inL12 hF hG hd u).normSq.add (rightError_inL12 hF hG hd u).normSq
  simp_rw [transform_leftError hF hG hd, transform_rightError hF hG hd] at hp
  exact hp

/-- Sum of the four squared traces, with the bottom traces first. -/
abbrev physicalSize (F G : ℂ → ℂ) :=
  sizeAt (trace F 0) (trace G 0) (trace F π) (trace G π)

abbrev physicalForm (F G : ℂ → ℂ) :=
  formAt (trace F 0) (trace G 0) (trace F π) (trace G π)

/-- The two horizontal identities hold at every frequency. The three pairs
of densities are integrable and have equal integrals. -/
structure FourierData (u δ : ℝ) (F G : ℂ → ℂ) (l b c r : ℝ → ℂ) : Prop where
  hc : ∀ s : ℝ, c s = Real.exp (-π * s) * l s
  hr : ∀ s : ℝ, r s = Real.exp (-π * s) * b s
  size : Parseval (physicalSize F G) (sizeAt l b c r)
  form : Parseval (physicalForm F G) (formAt l b c r)
  error : Parseval (physicalError u δ F G) (errorAt u δ l b c r)

theorem bridge (hF : Regular F) (hG : Regular G) (hd : δ ∈ Icc 0 π) (u : ℝ) :
    FourierData u δ F G (transform (trace F 0)) (transform (trace G 0))
      (transform (trace F π)) (transform (trace G π)) := by
  have hz := left_mem_Icc.mpr pi_pos.le
  have ht := right_mem_Icc.mpr pi_pos.le
  exact ⟨hF.transform_trace ht, hG.transform_trace ht,
    parseval_size (hF.trace_inL12 hz) (hG.trace_inL12 hz) (hF.trace_inL12 ht) (hG.trace_inL12 ht),
    parseval_form (hF.trace_inL12 hz) (hG.trace_inL12 hz) (hF.trace_inL12 ht) (hG.trace_inL12 ht),
    parseval_error hF hG hd u⟩

/-- The direct estimate on the physical strip. -/
theorem integral_bound (hF : Regular F) (hG : Regular G)
    (hu : 0.295 ≤ u) (hU : u ≤ 0.52) (hd : 1.28 ≤ δ) (hD : δ ≤ 1.68) :
    (∫ x, physicalSize F G x) ≤
      200 * (∫ x, physicalForm F G x) + 72004 * (∫ x, physicalError u δ F G x) := by
  have hp := bridge hF hG (δ := δ) ⟨by linarith, by linarith [pi_gt_three]⟩ u
  rw [← hp.size.equality, ← hp.form.equality, ← hp.error.equality]
  exact Welding.integral_bound hu hU hd hD _ _ _ _ (ae_of_all _ hp.hc) (ae_of_all _ hp.hr)
    hp.size.frequency hp.form.frequency hp.error.frequency

/-- Conversion used by the single-order absorption theorem. -/
theorem modeBounds {m C N S M : ℝ} (hF : Regular F) (hG : Regular G) (hd : δ ∈ Icc 0 π)
    (hm : m * N^2 ≤ ∫ x, physicalSize F G x)
    (he : (∫ x, physicalForm F G x) ≤ C * N * S)
    (hε : (∫ x, physicalError u δ F G x) ≤ m / 144008 * N^2 + C * (S + M)^2) :
    ModeBounds u δ m C N S M := by
  have hp := bridge hF hG hd u
  exact ⟨_, _, _, _, ae_of_all _ hp.hc, ae_of_all _ hp.hr, hp.size.frequency, hp.form.frequency,
    hp.error.frequency, hm.trans_eq hp.size.equality.symm, hp.form.equality.trans_le he,
    hp.error.equality.trans_le hε⟩

/-- Form and shift defects tending to zero preclude a nonzero limiting trace mass. -/
theorem no_concentration {F G : ℕ → ℂ → ℂ}
    (hu : 0.295 ≤ u) (hU : u ≤ 0.52) (hd : 1.28 ≤ δ) (hD : δ ≤ 1.68)
    (hF : ∀ k, Regular (F k)) (hG : ∀ k, Regular (G k))
    (hE : Tendsto (fun k => ∫ x, physicalForm (F k) (G k) x) atTop (𝓝 0))
    (hε : Tendsto (fun k => ∫ x, physicalError u δ (F k) (G k) x) atTop (𝓝 0)) :
    Tendsto (fun k => ∫ x, physicalSize (F k) (G k) x) atTop (𝓝 0) := by
  have ht := (hE.const_mul (200 : ℝ)).add (hε.const_mul (72004 : ℝ))
  rw [mul_zero, mul_zero, add_zero] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht ?_
    (fun k => integral_bound (hF k) (hG k) hu hU hd hD)
  intro k
  apply integral_nonneg
  intro x
  exact add_nonneg (add_nonneg (add_nonneg (Complex.normSq_nonneg _)
    (Complex.normSq_nonneg _)) (Complex.normSq_nonneg _)) (Complex.normSq_nonneg _)

/-- It now suffices to establish bounds on the ordinary strip functions arising
from each glued datum. The constants in their exponential decay can vary freely. -/
theorem stripEstimates_of_physical {L κ m C : ℝ} {N : Gauge}
    (hu : 0.295 ≤ u) (hU : u ≤ 0.52) (hd : 1.28 ≤ δ) (hD : δ ≤ 1.68)
    (hm : 0 < m) (hC : 0 < C)
    (h : ∀ᶠ n : ℕ in atTop, ∀ d : Data n, d.Glued L →
      ∀ M : ℝ, (∀ x ∈ Icc (0:ℝ) 1, |d.left x| ≤ M) →
      ∃ F G : ℂ → ℂ, Regular F ∧ Regular G ∧
        m * (N n d)^2 ≤ (∫ x, physicalSize F G x) ∧
        (∫ x, physicalForm F G x) ≤ C * N n d * cost κ d ∧
        (∫ x, physicalError u δ F G x) ≤
          m / 144008 * (N n d)^2 + C * (cost κ d + M)^2) :
    StripEstimates L κ N := by
  refine ⟨u, δ, m, C, hu, hU, hd, hD, hm, hC, ?_⟩
  filter_upwards [h] with n hn
  intro d hg M hM
  obtain ⟨F, G, hF, hG, hp, he, hε⟩ := hn d hg M hM
  exact modeBounds hF hG ⟨by linarith, by linarith [pi_gt_three]⟩ hp he hε

end TetrationEnergy.Single.Strip

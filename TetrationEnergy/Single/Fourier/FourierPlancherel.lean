import TetrationEnergy.WeldingIntegral
import Mathlib.Analysis.Fourier.LpSpace

/-!
Real-line Plancherel for ordinary integral Fourier transforms. We identify
the integral transform of an L¹ ∩ L² function with its L² representative
by testing against smooth compactly supported functions.
-/
set_option autoImplicit false
noncomputable section

namespace TetrationEnergy.Single.Strip

open Filter MeasureTheory Real Welding SchwartzMap
open scoped ContDiff FourierTransform ComplexInnerProductSpace

variable {f g : ℝ → ℂ}

/-- The angular-frequency normalization used in the strip estimates. -/
def transform (f : ℝ → ℂ) (s : ℝ) : ℂ :=
  (↑((Real.sqrt (2 * π))⁻¹) : ℂ) *
    ∫ x : ℝ, Complex.exp (-(s:ℂ) * x * Complex.I) * f x

theorem transform_eq (f : ℝ → ℂ) (s : ℝ) :
    transform f s = ↑((Real.sqrt (2 * π))⁻¹) * 𝓕 f (s / (2 * π)) := by
  rw [transform, Real.fourier_real_eq_integral_exp_smul]
  congr 1
  apply integral_congr_ae
  filter_upwards with x
  rw [smul_eq_mul, show -2 * π * x * (s / (2 * π)) = -s * x by
    field_simp, Complex.ofReal_mul, Complex.ofReal_neg]

/-- Both the integral transform and the Hilbert space transform apply. -/
structure InL12 (f : ℝ → ℂ) : Prop where
  integrable : Integrable f
  memLp : MemLp f 2

theorem InL12.sub (hf : InL12 f) (hg : InL12 g) : InL12 (fun x => f x - g x) :=
  ⟨hf.integrable.sub hg.integrable, hf.memLp.sub hg.memLp⟩

theorem InL12.const_mul (hf : InL12 f) (a : ℂ) : InL12 (fun x => a * f x) :=
  ⟨hf.integrable.const_mul a, hf.memLp.const_mul a⟩

theorem InL12.translate (hf : InL12 f) (a : ℝ) : InL12 (fun x => f (x + a)) :=
  ⟨hf.integrable.comp_add_right a, hf.memLp.comp_measurePreserving
    (measurePreserving_add_right volume a)⟩

private theorem test_fourier (hf : InL12 f) (φ : 𝓢(ℝ, ℂ)) :
    ∫ x, φ x • 𝓕 f x = ∫ x, φ x • (𝓕 hf.memLp.toLp) x := by
  calc
    _ = ∫ x, 𝓕 φ x • f x := by
      symm
      simpa using! VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ ℝ)
        Real.continuous_fourierChar continuous_inner φ.integrable hf.integrable
    _ = Lp.toTemperedDistribution hf.memLp.toLp (𝓕 φ) := by
      rw [Lp.toTemperedDistribution_apply]
      apply integral_congr_ae
      filter_upwards [hf.memLp.coeFn_toLp] with x hx
      rw [hx]
    _ = Lp.toTemperedDistribution (𝓕 hf.memLp.toLp) φ := by
      exact congrArg (fun T : 𝓢'(ℝ, ℂ) => T φ)
        (Lp.fourier_toTemperedDistribution_eq hf.memLp.toLp)
    _ = _ := Lp.toTemperedDistribution_apply _ _

theorem InL12.fourier_ae (hf : InL12 f) :
    𝓕 f =ᵐ[volume] (fun x => (𝓕 hf.memLp.toLp) x) := by
  have hcont : Continuous (𝓕 f) := by
    rw [← Real.fourierTransform_toLp (memLp_one_iff_integrable.mpr hf.integrable)]
    exact (Real.Lp.fourierTransform _).continuous
  apply ae_eq_of_integral_contDiff_smul_eq hcont.locallyIntegrable
    ((Lp.memLp _).locallyIntegrable (by norm_num))
  intro ψ hψ hcp
  have hc : HasCompactSupport (Complex.ofRealCLM ∘ ψ) := hcp.comp_left rfl
  have hd : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ ψ) := by fun_prop
  simpa using test_fourier hf (hc.toSchwartzMap hd)

/-- A pair of densities with matching physical and Fourier integrals. -/
structure Parseval (p q : ℝ → ℝ) : Prop where
  physical : Integrable p
  frequency : Integrable q
  equality : (∫ s, q s) = ∫ x, p x

variable {p q r t : ℝ → ℝ}

theorem Parseval.add (h : Parseval p q) (h' : Parseval r t) :
    Parseval (fun x => p x + r x) (fun s => q s + t s) := by
  refine ⟨h.physical.add h'.physical, h.frequency.add h'.frequency, ?_⟩
  rw [integral_add h.frequency h'.frequency, integral_add h.physical h'.physical,
    h.equality, h'.equality]

theorem Parseval.sub (h : Parseval p q) (h' : Parseval r t) :
    Parseval (fun x => p x - r x) (fun s => q s - t s) := by
  refine ⟨h.physical.sub h'.physical, h.frequency.sub h'.frequency, ?_⟩
  rw [integral_sub h.frequency h'.frequency, integral_sub h.physical h'.physical,
    h.equality, h'.equality]

private theorem cross_re (z w : ℂ) : cross z w = RCLike.re ⟪z, w⟫ := by
  simp [cross, mul_comm]

private theorem cross_of_L2 (a b : Lp ℂ 2 (volume : Measure ℝ))
    (ha : ∀ᵐ x, f x = a x) (hb : ∀ᵐ x, g x = b x) :
    Integrable (fun x => cross (f x) (g x)) ∧
      (∫ x, cross (f x) (g x)) = RCLike.re ⟪a, b⟫ := by
  have h : (fun x => cross (f x) (g x)) =ᵐ[volume] (fun x => RCLike.re ⟪a x, b x⟫) := by
    filter_upwards [ha, hb] with x hx hy
    rw [hx, hy, cross_re]
  have hi := L2.integrable_inner (𝕜 := ℂ) a b
  refine ⟨hi.re.congr h.symm, ?_⟩
  rw [integral_congr_ae h, integral_re hi, L2.inner_def]

private theorem transform_cross_eq (f g : ℝ → ℂ) (s : ℝ) :
    cross (transform f s) (transform g s) =
      (2 * π)⁻¹ * cross (𝓕 f (s / (2 * π))) (𝓕 g (s / (2 * π))) := by
  rw [transform_eq, transform_eq]
  have h : (2 * π)⁻¹ = ((Real.sqrt (2 * π))⁻¹)^2 := by
    rw [inv_pow, Real.sq_sqrt (by positivity)]
  rw [h]
  simp only [cross, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

/-- Plancherel with the angular-frequency change of variables and the real pairing. -/
theorem InL12.cross (hf : InL12 f) (hg : InL12 g) :
    Parseval (fun x => Welding.cross (f x) (g x))
      (fun s => Welding.cross (transform f s) (transform g s)) := by
  obtain ⟨hp, hp'⟩ := cross_of_L2 (f := f) (g := g) hf.memLp.toLp hg.memLp.toLp
    hf.memLp.coeFn_toLp.symm hg.memLp.coeFn_toLp.symm
  obtain ⟨hq, hq'⟩ := cross_of_L2 (f := 𝓕 f) (g := 𝓕 g)
    (𝓕 hf.memLp.toLp) (𝓕 hg.memLp.toLp) hf.fourier_ae hg.fourier_ae
  have hπ : 0 < 2 * π := by positivity
  simp_rw [transform_cross_eq]
  refine ⟨hp, (hq.comp_div hπ.ne').const_mul _, ?_⟩
  rw [integral_const_mul, Measure.integral_comp_div
    (fun ξ => Welding.cross (𝓕 f ξ) (𝓕 g ξ)) (2 * π),
    abs_of_pos hπ, smul_eq_mul, inv_mul_cancel_left₀ hπ.ne', hp', hq', Lp.inner_fourier_eq]

theorem InL12.normSq (hf : InL12 f) :
    Parseval (fun x => Complex.normSq (f x))
      (fun s => Complex.normSq (transform f s)) := by
  simpa only [Complex.normSq_apply, Welding.cross] using hf.cross hf

theorem InL12.memLp_transform (hf : InL12 f) :
    MemLp (transform f) 2 := by
  have hcont : Continuous (𝓕 f) := by
    rw [← Real.fourierTransform_toLp (memLp_one_iff_integrable.mpr hf.integrable)]
    exact (Real.Lp.fourierTransform _).continuous
  have h : Continuous (transform f) := by
    simp_rw [funext (transform_eq f)]
    exact continuous_const.mul (hcont.comp (continuous_id.div_const _))
  rw [memLp_two_iff_integrable_sq_norm h.aestronglyMeasurable]
  simpa only [Complex.normSq_eq_norm_sq] using hf.normSq.frequency

theorem integrable_kernel {f : ℝ → ℂ} (hf : Integrable f) (s : ℝ) :
    Integrable (fun x : ℝ => Complex.exp (-(s:ℂ) * x * Complex.I) * f x) := by
  refine hf.norm.mono' (Continuous.aestronglyMeasurable (by fun_prop) |>.mul
    hf.aestronglyMeasurable) ?_
  filter_upwards with x
  simp [Complex.norm_exp]

theorem transform_sub (hf : Integrable f) (hg : Integrable g) (s : ℝ) :
    transform (fun x => f x - g x) s = transform f s - transform g s := by
  simp only [transform, mul_sub, integral_sub (integrable_kernel hf s) (integrable_kernel hg s)]

theorem transform_const_mul (f : ℝ → ℂ) (a : ℂ) (s : ℝ) :
    transform (fun x => a * f x) s = a * transform f s := by
  unfold transform
  rw [mul_left_comm a]
  congr 1
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  exact mul_left_comm _ _ _

theorem transform_translate (f : ℝ → ℂ) (a s : ℝ) :
    transform (fun x => f (x + a)) s =
      Complex.exp ((s:ℂ) * a * Complex.I) * transform f s := by
  unfold transform
  rw [mul_left_comm (Complex.exp _)]
  congr 1
  rw [← integral_const_mul]
  symm
  rw [← integral_add_right_eq_self (fun x : ℝ =>
    Complex.exp ((s:ℂ) * a * Complex.I) * (Complex.exp (-(s:ℂ) * x * Complex.I) * f x)) a]
  apply integral_congr_ae
  filter_upwards with x
  rw [← mul_assoc, ← Complex.exp_add, Complex.ofReal_add]
  congr 2
  ring

end TetrationEnergy.Single.Strip

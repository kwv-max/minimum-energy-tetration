import TetrationEnergy.Single.Sobolev.JuliaJets

/-! The original Julia identities for continuous weak representatives.
Only the left germ of the composition and the right germ of the product
enter the identities. Values off the closed interval are arbitrary. -/

set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single
open Set Filter Topology MeasureTheory

variable {n j : ℕ} {v : ℝ → ℝ} {L : ℝ}

/-- The continuous representative of an Hⁿ⁺¹ function is Cⁿ on the
closed interval, with no normalization imposed at zero. -/
theorem InSobolev.contDiffOn (hw : InSobolev (n+1) v) (hc : ContinuousOn v (Icc 0 1)) :
    ContDiffOn ℝ n v (Icc 0 1) := by
  obtain ⟨⟨c,u⟩,hu,_⟩ := InSobolev.iff_unique.mp hw
  have he : EqOn v (u.shifted c) (Icc 0 1) :=
    Measure.eqOn_Icc_of_ae_eq volume zero_ne_one hu hc (u.shifted_continuous c)
  exact (show ContDiffOn ℝ n (u.shifted c) (Icc 0 1) from
    contDiffOn_const.add u.contDiff).congr he

/-- A finite-order extension on the line. Extend the highest derivative
continuously by constants, then recover the lower derivatives by integration. -/
theorem contDiff_extension_Icc {a b : ℝ} (hab : a < b) (hv : ContDiffOn ℝ n v (Icc a b)) :
    ∃ g : ℝ → ℝ, ContDiff ℝ n g ∧ EqOn v g (Icc a b) := by
  induction n generalizing v with
  | zero =>
    let r := fun x : ℝ => max a (min x b)
    have hr (x : ℝ) : r x ∈ Icc a b := ⟨le_max_left _ _, max_le hab.le (min_le_right _ _)⟩
    refine ⟨v ∘ r, ?_, fun x hx => ?_⟩
    · rw [Nat.cast_zero, contDiff_zero]
      exact hv.continuousOn.comp_continuous (by unfold r; fun_prop) hr
    · simp only [Function.comp_apply, r, min_eq_left hx.2, max_eq_right hx.1]
  | succ n ih =>
    rw [Nat.cast_succ, contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Icc hab)] at hv
    obtain ⟨f,hf,he⟩ := ih hv.2.2
    let g := fun x => v a + ∫ y in a..x, f y
    have hg (x : ℝ) : HasDerivAt g (f x) x :=
      (intervalIntegral.integral_hasDerivAt_right (hf.continuous.intervalIntegrable a x)
        (hf.continuous.stronglyMeasurableAtFilter _ _) hf.continuous.continuousAt).const_add _
    refine ⟨g, ?_, ?_⟩
    · rw [Nat.cast_succ, contDiff_succ_iff_deriv]
      refine ⟨fun x => (hg x).differentiableAt, by simp, ?_⟩
      rwa [show deriv g = f from funext fun x => (hg x).deriv]
    intro x hx
    have hd (y : ℝ) (hy : y ∈ Ioo a x) : HasDerivAt v (f y) y := by
      have hyb := hy.2.trans_le hx.2
      have hm : y ∈ Icc a b := ⟨hy.1.le,hyb.le⟩
      rw [← he hm]
      exact (hv.1 y hm).hasDerivWithinAt.hasDerivAt (Icc_mem_nhds hy.1 hyb)
    have heq := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.1
      (hv.1.continuousOn.mono (Icc_subset_Icc_right hx.2)) hd (hf.continuous.intervalIntegrable a x)
    simp [g, heq]

/-- The scalar defect using Taylor polynomials agrees, derivative by
derivative, with the defect using the original one-sided functions. -/
theorem intervalError_iteratedDeriv_one_sided (hL : 0 ≤ L)
    (hv : ContDiffOn ℝ n v (Icc 0 1)) (hj : j ≤ n) :
    iteratedDeriv j (intervalError n v L) 0 =
      iteratedDerivWithin j (fun x => v (Real.exp (L*x))) (Iic 0) 0 -
        iteratedDerivWithin j (fun x => L * Real.exp (L*x) * v x) (Ici 0) 0 := by
  obtain ⟨g,hg,he⟩ := contDiff_extension_Icc zero_lt_one hv
  have hg' : ContDiff ℝ j g := hg.of_le (by exact_mod_cast hj)
  have h₁ : EqOn (fun x => v (Real.exp (L*x))) (fun x => g (Real.exp (L*x))) (Iic 0) :=
    fun x hx => he ⟨(Real.exp_pos _).le,Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hL hx)⟩
  have h₀ : (fun x => L * Real.exp (L*x) * v x) =ᶠ[𝓝[Ici 0] 0]
      (fun x => L * Real.exp (L*x) * g x) := by
    filter_upwards [Icc_mem_nhdsGE (zero_lt_one : (0:ℝ) < 1)] with x hx
    rw [he hx]
  have hleft : ContDiffAt ℝ j (fun x => g (Real.exp (L*x))) 0 :=
    (hg'.comp (show ContDiff ℝ j (fun x => Real.exp (L*x)) by fun_prop)).contDiffAt
  have hright : ContDiffAt ℝ j (fun x => L * Real.exp (L*x) * g x) 0 :=
    (show ContDiffAt ℝ j (fun x => L * Real.exp (L*x)) 0 by fun_prop).mul hg'.contDiffAt
  rw [intervalError_congr n L he, intervalError_iteratedDeriv L hg.contDiffAt hg.contDiffAt hj,
    iteratedDerivWithin_congr (n := j) h₁ self_mem_Iic,
    h₀.iteratedDerivWithin_eq (h₀.eq_of_nhdsWithin self_mem_Ici),
    iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Iic _) hleft self_mem_Iic,
    iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Ici _) hright self_mem_Ici]

theorem AdmissibleFunction.julia_one_sided (h : AdmissibleFunction n L v)
    (hL : 0 < L) (j : ℕ) (hj : j ≤ n) :
    iteratedDerivWithin j (fun x => v (Real.exp (L*x))) (Iic 0) 0 =
      iteratedDerivWithin j (fun x => L * Real.exp (L*x) * v x) (Ici 0) 0 := by
  have he := h.2.2.2 j hj
  rwa [intervalError_iteratedDeriv_one_sided hL.le (h.1.contDiffOn h.2.1) hj, sub_eq_zero] at he

theorem admissibleFunction_iff_julia_one_sided (hL : 0 < L)
    (hw : InSobolev (n+1) v) (hc : ContinuousOn v (Icc 0 1)) :
    AdmissibleFunction n L v ↔ v 0 = 1 ∧ ∀ j ≤ n,
      iteratedDerivWithin j (fun x => v (Real.exp (L*x))) (Iic 0) 0 =
        iteratedDerivWithin j (fun x => L * Real.exp (L*x) * v x) (Ici 0) 0 := by
  refine ⟨fun h => ⟨h.2.2.1,h.julia_one_sided hL⟩, ?_⟩
  rintro ⟨hv,hj⟩
  refine ⟨hw,hc,hv,fun j hi => ?_⟩
  rw [intervalError_iteratedDeriv_one_sided hL.le (hw.contDiffOn hc) hi, hj j hi, sub_self]

end TetrationEnergy.Single

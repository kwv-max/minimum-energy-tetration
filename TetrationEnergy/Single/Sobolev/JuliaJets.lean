import TetrationEnergy.Single.Sobolev.JuliaJetsBasic
import TetrationEnergy.Single.Sobolev.JuliaJetsSmooth

/-! The finite Julia equation expressed with actual scalar derivatives.
Endpoint Taylor polynomials can be replaced by any sufficiently smooth
local representatives at zero and one. No sign assumption on L is needed. -/

set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single
open Set

variable {n j : ℕ} {t L : ℝ} {v : ℝ → ℝ}

/-- The Taylor polynomial encodes the prescribed interval jet, even if v
has only one-sided derivatives. -/
theorem intervalTaylor_deriv (n : ℕ) (v : ℝ → ℝ) (t : ℝ) (hj : j ≤ n) :
    iteratedDeriv j (intervalTaylor n v t) t =
      iteratedDerivWithin j v (Icc 0 1) t := by
  cases j with
  | zero => simp [intervalTaylor]
  | succ j =>
    unfold intervalTaylor
    rw [iteratedDeriv_const_add (Nat.succ_pos j), iteratedDeriv_fun_sum (fun _ _ => by fun_prop)]
    rw [Finset.sum_eq_single_of_mem j (Finset.mem_range.mpr hj)]
    · rw [iteratedDeriv_const_mul_field, iteratedDeriv_comp_sub_const _ (fun x => x^(j+1))]
      simp only [sub_self, iteratedDeriv_fun_pow_zero]
      exact div_mul_cancel₀ _ (by positivity)
    · intro i _ hij
      rw [iteratedDeriv_const_mul_field, iteratedDeriv_comp_sub_const _ (fun x => x^(i+1))]
      simp only [sub_self, iteratedDeriv_fun_pow_zero, if_neg (show j.succ ≠ i+1 by omega),
        Nat.cast_zero, mul_zero]

theorem intervalTaylor_jetEq (ht : t ∈ Icc (0 : ℝ) 1) (hd : ContDiffAt ℝ n v t) :
    JetEq n t (intervalTaylor n v t) v := by
  intro j hj
  rw [intervalTaylor_deriv _ _ _ hj]
  exact iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one)
    (hd.of_le (by exact_mod_cast hj)) ht

/-- The scalar defect of the original Julia equation has exactly the same
jet as the defect used to define the weak admissibility constraint. -/
theorem intervalError_iteratedDeriv (L : ℝ) (h₀ : ContDiffAt ℝ n v 0)
    (h₁ : ContDiffAt ℝ n v 1) (hj : j ≤ n) :
    iteratedDeriv j (intervalError n v L) 0 =
      iteratedDeriv j (fun x => v (Real.exp (L*x))) 0 -
        iteratedDeriv j (fun x => L * Real.exp (L*x) * v x) 0 := by
  let u : ℝ → ℝ := fun x => Real.exp (L*x)
  let a : ℝ → ℝ := fun x => L * Real.exp (L*x)
  have hu : ContDiffAt ℝ n u 0 := by unfold u; fun_prop
  have ha : ContDiffAt ℝ n a 0 := by unfold a; fun_prop
  have hl := intervalTaylor_jetEq (left_mem_Icc.mpr zero_le_one) h₀
  have hr : JetEq n (u 0) (intervalTaylor n v 1) v := by
    simpa [u] using intervalTaylor_jetEq (right_mem_Icc.mpr zero_le_one) h₁
  have hm := hr.comp_of_contDiff (JetEq.refl n 0 u)
    (by unfold intervalTaylor; fun_prop) (by simpa [u] using h₁) hu hu
  have hp := (JetEq.refl n 0 a).mul_of_contDiff hl ha ha (by unfold intervalTaylor; fun_prop) h₀
  change iteratedDeriv j (intervalTaylor n v 1 ∘ u - a * intervalTaylor n v 0) 0 = _
  have hp' : ContDiffAt ℝ j (a * intervalTaylor n v 0) 0 :=
    (ha.of_le (by exact_mod_cast hj : (j : WithTop ℕ∞) ≤ n)).mul
      (show ContDiffAt ℝ j (intervalTaylor n v 0) 0 by unfold intervalTaylor; fun_prop)
  rw [iteratedDeriv_sub (by unfold u intervalTaylor; fun_prop) hp', hm j hj, hp j hj]
  rfl

/-- The Julia equations for a weak Sobolev representative with two-sided
Cⁿ data at the two endpoints. -/
theorem AdmissibleFunction.julia_jets_of_contDiffAt (h : AdmissibleFunction n L v)
    (h₀ : ContDiffAt ℝ n v 0) (h₁ : ContDiffAt ℝ n v 1) (j : ℕ) (hj : j ≤ n) :
    iteratedDeriv j (fun x => v (Real.exp (L*x))) 0 =
      iteratedDeriv j (fun x => L * Real.exp (L*x) * v x) 0 := by
  have he := h.2.2.2 j hj
  rwa [intervalError_iteratedDeriv L h₀ h₁ hj, sub_eq_zero] at he

theorem AdmissibleFunction.julia_jets (h : AdmissibleFunction n L v)
    (ha : AnalyticOnNhd ℝ v (Icc 0 1)) (j : ℕ) (hj : j ≤ n) :
    iteratedDeriv j (fun x => v (Real.exp (L*x))) 0 =
      iteratedDeriv j (fun x => L * Real.exp (L*x) * v x) 0 :=
  h.julia_jets_of_contDiffAt (ha 0 (by simp)).contDiffAt (ha 1 (by simp)).contDiffAt j hj

theorem admissibleFunction_iff_julia_jets_of_sobolev
    (hw : InSobolev (n+1) v) (hc : ContinuousOn v (Icc 0 1))
    (h₀ : ContDiffAt ℝ n v 0) (h₁ : ContDiffAt ℝ n v 1) :
    AdmissibleFunction n L v ↔ v 0 = 1 ∧ ∀ j ≤ n,
      iteratedDeriv j (fun x => v (Real.exp (L*x))) 0 =
        iteratedDeriv j (fun x => L * Real.exp (L*x) * v x) 0 := by
  refine ⟨fun h => ⟨h.2.2.1, h.julia_jets_of_contDiffAt h₀ h₁⟩, ?_⟩
  rintro ⟨hv, hj⟩
  refine ⟨hw, hc, hv, fun j hi => ?_⟩
  rw [intervalError_iteratedDeriv L h₀ h₁ hi, hj j hi, sub_self]

theorem admissibleFunction_iff_julia_jets_of_contDiffAt
    (ha : ∀ x ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ (n+1 : ℕ) v x) :
    AdmissibleFunction n L v ↔ v 0 = 1 ∧ ∀ j ≤ n,
      iteratedDeriv j (fun x => v (Real.exp (L*x))) 0 =
        iteratedDeriv j (fun x => L * Real.exp (L*x) * v x) 0 := by
  have hn : (n : WithTop ℕ∞) ≤ ↑(n+1 : ℕ) := by exact_mod_cast Nat.le_succ n
  exact admissibleFunction_iff_julia_jets_of_sobolev (.of_contDiffAt ha)
    (fun x hx => (ha x hx).continuousAt.continuousWithinAt)
    ((ha 0 (by simp)).of_le hn) ((ha 1 (by simp)).of_le hn)

/-- On an analytic neighborhood of the closed interval, admissibility is
exactly the normalization and the original scalar Julia equations. -/
theorem admissibleFunction_iff_julia_jets (ha : AnalyticOnNhd ℝ v (Icc 0 1)) :
    AdmissibleFunction n L v ↔ v 0 = 1 ∧ ∀ j ≤ n,
      iteratedDeriv j (fun x => v (Real.exp (L*x))) 0 =
        iteratedDeriv j (fun x => L * Real.exp (L*x) * v x) 0 :=
  admissibleFunction_iff_julia_jets_of_contDiffAt fun x hx => (ha x hx).contDiffAt

end TetrationEnergy.Single

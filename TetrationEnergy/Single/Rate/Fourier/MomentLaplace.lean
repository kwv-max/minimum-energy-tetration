import TetrationEnergy.Single.Rate.Basic
import TetrationEnergy.Single.Contour.ContourDecay

/-! The uniform moment bound on a horizontal line reduces to two gamma integrals.
The substitution r = exp (-x) gives the decay at the two ends of the line. -/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Rate
open Set Filter Topology Real MeasureTheory Metric Strip
open Complex (I)
open scoped ComplexConjugate
variable {T d ν a b y c K : ℝ} {S M E A : ℂ → ℂ}

private theorem half_laplace {f : ℝ → ℂ} {B : ℝ}
    (hν : 0 < ν) (hc : 0 < c) (hB : 0 ≤ B)
    (hf : ∀ x ∈ Ioi (0:ℝ), ‖f x‖ ≤ B * (exp (-ν*x) * exp (-(c*exp (-x))))) :
    ‖∫ x in Ioi (0:ℝ), f x‖ ≤ B * ((1/c)^ν * Gamma ν) := by
  have hd : ∀ r ∈ Ioo (0:ℝ) 1, HasDerivWithinAt (fun s => -log s) (-(r⁻¹))
      (Ioo 0 1) r := fun r hr => (Real.hasDerivAt_log hr.1.ne').neg.hasDerivWithinAt
  have hi : InjOn (fun r => -log r) (Ioo (0:ℝ) 1) := by
    intro r hr s hs he
    simpa only [Real.exp_log hr.1,Real.exp_log hs.1] using
      congrArg Real.exp (neg_inj.mp he)
  have him : (fun r => -log r) '' Ioo (0:ℝ) 1 = Ioi 0 := by
    ext x
    constructor
    · rintro ⟨r,hr,rfl⟩
      exact neg_pos.mpr (Real.log_neg hr.1 hr.2)
    · intro hx
      exact ⟨exp (-x),⟨exp_pos _,exp_lt_one_iff.mpr (neg_neg_of_pos hx)⟩,
        by simp only [Real.log_exp,neg_neg]⟩
  have h := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hd hi f
  rw [him] at h
  rw [h]
  apply Contour.laplace_bound hν hc hB
  intro r hr
  rw [norm_smul,Real.norm_eq_abs,abs_abs,abs_neg,abs_of_pos (inv_pos.mpr hr.1)]
  apply (mul_le_mul_of_nonneg_left (hf _ (neg_pos.mpr (Real.log_neg hr.1 hr.2)))
    (inv_pos.mpr hr.1).le).trans_eq
  rw [neg_neg,exp_log hr.1,Real.rpow_sub_one hr.1.ne',Real.rpow_def_of_pos hr.1,
    show -ν * -log r = log r * ν by ring]
  ring

theorem moment_laplace {f : ℝ → ℂ} {B : ℝ} (n : ℕ)
    (hν : 0 < ν) (hc : 0 < c) (hB : 0 ≤ B)
    (hf : ∀ x, ‖f x‖ ≤ B * (exp (-ν * |x|) * exp (-(c*((n:ℝ)+1)*exp (-|x|))))) :
    ‖∫ x, f x‖ ≤ (2*B*((1/c)^ν * Gamma ν)) * decay ν n := by
  by_cases hi : Integrable f
  · have hp := half_laplace (f := f) hν (show 0 < c*((n:ℝ)+1) by positivity) hB
      (fun x hx => by simpa only [abs_of_pos (show 0 < x from hx)] using hf x)
    have hn := half_laplace (f := fun x => f (-x)) hν
      (show 0 < c*((n:ℝ)+1) by positivity) hB
      (fun x hx => by simpa only [abs_neg,abs_of_pos (show 0 < x from hx)] using hf (-x))
    have he : (∫ x, f x) = (∫ x in Ioi (0:ℝ), f x) + ∫ x in Ioi (0:ℝ), f (-x) := by
      rw [integral_comp_neg_Ioi,neg_zero,add_comm,
        ← setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi hi.integrableOn
          hi.integrableOn,Iic_union_Ioi,Measure.restrict_univ]
    rw [he]
    apply (norm_add_le _ _).trans
    apply (add_le_add hp hn).trans_eq
    rw [show 1 / (c * ((n:ℝ)+1)) = (1/c) * ((n:ℝ)+1)⁻¹ by field_simp,
      Real.mul_rpow (by positivity) (by positivity),Real.inv_rpow (by positivity),
      decay, Real.rpow_neg (by positivity : 0 ≤ (n:ℝ)+1)]
    ring
  · rw [integral_undef hi,norm_zero]
    have hg := Real.Gamma_pos_of_pos hν
    unfold decay
    positivity

end TetrationEnergy.Single.Rate


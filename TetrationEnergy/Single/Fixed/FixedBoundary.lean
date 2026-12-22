import TetrationEnergy.Single.Fixed.FixedApproximation
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-! Boundary points of the disk in the coordinate V. The two signs of q
describe the two semicircles in a single calculation. -/

set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Fixed
open Real
open Complex (I)
open scoped ComplexConjugate

def arcPoint (q : ℂ) (t : ℝ) : ℂ := ((sinh t : ℂ) + q)/(cosh t : ℂ)

theorem arcPoint_eq (t : ℝ) :
    arcPoint I t = (tanh t : ℂ) + I/(cosh t : ℂ) := by
  rw [arcPoint, add_div, tanh_eq_sinh_div_cosh,Complex.ofReal_div]

theorem arcPoint_conj (t : ℝ) : arcPoint (-I) t = conj (arcPoint I t) := by
  simp only [arcPoint,map_div₀,map_add,Complex.conj_ofReal,Complex.conj_I]

theorem arcPoint_neg (t : ℝ) : arcPoint I (-t) = -conj (arcPoint I t) := by
  rw [← arcPoint_conj,arcPoint,arcPoint,sinh_neg,cosh_neg,Complex.ofReal_neg,← neg_div]
  ring

private theorem sech_bound (t : ℝ) : 1/cosh t ≤ 2*exp (-t) := by
  rw [exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (cosh_pos _) (exp_pos _),cosh_eq]
  linarith only [exp_pos (-t)]

theorem arcPoint_unit {q : ℂ} (hq : q = I ∨ q = -I) (t : ℝ) :
    ‖arcPoint q t‖ = 1 := by
  have hr : q.re = 0 := by rcases hq with rfl|rfl <;> simp
  have hs : Complex.normSq q = 1 := by rcases hq with rfl|rfl <;> simp
  have hc := cosh_pos t
  have he : ‖arcPoint q t‖^2 = 1 := by
    rw [Complex.sq_norm,arcPoint,Complex.normSq_div,Complex.normSq_add,
      Complex.normSq_ofReal,Complex.normSq_ofReal,hs,Complex.mul_re,Complex.conj_re,hr,
      Complex.ofReal_im]
    field_simp
    linarith only [cosh_sq_sub_sinh_sq t]
  nlinarith only [he,norm_nonneg (arcPoint q t)]

theorem arcPoint_close {q : ℂ} (hq : q = I ∨ q = -I) (t : ℝ) :
    ‖arcPoint q t - 1‖ ≤ 2*exp (-t) := by
  have hr : q.re = 0 := by rcases hq with rfl|rfl <;> simp
  have he : ‖arcPoint q t - 1‖^2 = 2*exp (-t)*(1/cosh t) := by
    rw [Complex.sq_norm, Complex.normSq_sub, Complex.normSq_eq_norm_sq, arcPoint_unit hq,
      Complex.normSq_one, map_one, mul_one, arcPoint, Complex.div_ofReal_re,
      Complex.add_re,hr,Complex.ofReal_re, ← cosh_sub_sinh]
    field_simp
    ring
  apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) (by positivity)
  rw [he,pow_two]
  exact mul_le_mul_of_nonneg_left (sech_bound t) (by positivity)

theorem arcPoint_deriv {q : ℂ} (hq : q = I ∨ q = -I) (t : ℝ) :
    HasDerivAt (arcPoint q) (-q*arcPoint q t / (cosh t : ℂ)) t := by
  have hc := Complex.ofReal_ne_zero.mpr (cosh_pos t).ne'
  have hs : (cosh t : ℂ)^2 - (sinh t : ℂ)^2 = 1 := by
    exact_mod_cast cosh_sq_sub_sinh_sq t
  have hq2 : q^2 = -1 := by rcases hq with rfl|rfl <;> simp
  have hd := ((hasDerivAt_sinh t).ofReal_comp.add_const q).fun_div
    (hasDerivAt_cosh t).ofReal_comp hc
  refine hd.congr_deriv ?_
  unfold arcPoint
  field_simp
  linear_combination hs + hq2

theorem arcPoint_deriv_bound {q : ℂ} (hq : q = I ∨ q = -I) (t : ℝ) :
    ‖deriv (arcPoint q) t‖ ≤ 2*exp (-t) := by
  have hn : ‖q‖ = 1 := by rcases hq with rfl|rfl <;> simp
  rw [(arcPoint_deriv hq t).deriv, norm_div,norm_mul,norm_neg,hn,arcPoint_unit hq,
    one_mul,Complex.norm_real,Real.norm_of_nonneg (cosh_pos _).le]
  exact sech_bound t

theorem B_reflect (L : ℝ) (l : Pairs) (z : ℂ) : B L l (-conj z) = conj (B L l z) := by
  simp [B,Pairs.reflect,map_ofNat]

theorem B_differentiable (L : ℝ) (l : Pairs) (z : ℂ) : DifferentiableAt ℂ (B L l) z := by
  have h := (Pairs.derivative l z).differentiableAt
  unfold B
  fun_prop

namespace Fit
variable {L r A : ℝ} {l : Pairs}

theorem B_lipschitz (h : Fit L l r A) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖B L l z - B L l 1‖ ≤ 0.16 * ‖z-1‖ :=
  (convex_closedBall (0:ℂ) 1).norm_image_sub_le_of_norm_deriv_le
    (fun w _ => B_differentiable L l w)
    (fun _ hw => (h.derivative_bound (mem_closedBall_zero_iff.mp hw)).le)
    (mem_closedBall_zero_iff.mpr (by simp)) (mem_closedBall_zero_iff.mpr hz)

theorem boundary_value (h : Fit L l r A) {q : ℂ} (hq : q = I ∨ q = -I) (t : ℝ) :
    ‖B L l (arcPoint q t) - B L l 1‖ ≤ 0.32*exp (-t) := by
  refine (h.B_lipschitz (arcPoint_unit hq t).le).trans ?_
  linarith only [arcPoint_close hq t]

theorem boundary_derivative (h : Fit L l r A) {q : ℂ} (hq : q = I ∨ q = -I)
    {f : ℝ → ℝ} {x d : ℝ} (hf : HasDerivAt f d x) (hd : |d| ≤ 1) :
    ∃ c : ℂ, HasDerivAt (fun t => B L l (arcPoint q (f t))) c x ∧ ‖c‖ ≤ 0.32*exp (-f x) := by
  have ha := (arcPoint_deriv hq (f x)).differentiableAt.hasDerivAt.scomp x hf
  have hb := (B_differentiable L l (arcPoint q (f x))).hasDerivAt.scomp x ha
  refine ⟨_,hb,?_⟩
  rw [norm_smul,norm_smul,Real.norm_eq_abs]
  have hc := (mul_le_of_le_one_left (norm_nonneg _) hd).trans (arcPoint_deriv_bound hq (f x))
  have hk := h.derivative_bound (arcPoint_unit hq (f x)).le
  exact (mul_le_mul hc hk.le (norm_nonneg _) (by positivity)).trans_eq (by ring)

end Fit
end TetrationEnergy.Single.Fixed

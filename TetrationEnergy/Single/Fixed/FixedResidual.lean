import TetrationEnergy.Single.Fixed.FixedBoundary
import Mathlib.Analysis.Calculus.Deriv.Star

/-! The residual and its derivative on the two infinite parts of the seam.
The bounded interval [0,16] is separate from these analytic tail estimates. -/

set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Fixed
open Real
open Complex (I)
open scoped ComplexConjugate

def scale (L : ℝ) := π / D L

def E (L : ℝ) (l : Pairs) (t : ℝ) : ℂ :=
  B L l (arcPoint I (scale L*t)) - B L l (arcPoint (-I) (scale L*g L t)) + (J L t : ℂ)

theorem Certificate.E_formula {L : ℝ} (h : Certificate L) (l : Pairs) (t : ℝ) :
    E L l t = B L l (arcPoint I (scale L*t)) -
      B L l (conj (arcPoint I (scale L*g L t))) - (log (deriv (g L) t) : ℂ) := by
  rw [E,arcPoint_conj,h.J_eq,Complex.ofReal_neg,sub_eq_add_neg _ (↑(log _):ℂ)]

theorem E_neg (L : ℝ) (l : Pairs) (t : ℝ) : E L l (-t) = conj (E L l t) := by
  rw [E,E,g_odd,J_even,mul_neg,mul_neg,arcPoint_neg,arcPoint_conj,arcPoint_neg,
    B_reflect,arcPoint_conj]
  rw [map_neg,B_reflect, map_add,map_sub,Complex.conj_ofReal]

private theorem scale_bounds {L : ℝ} (h : Certificate L) :
    0.60 < scale L ∧ scale L < 0.64 := ⟨h.strip.1,h.strip.2.1⟩

private theorem tail_comparison {L t : ℝ} (h : Certificate L) (ht : 16 ≤ t) :
    0.32*exp (-(scale L*t)) + 0.32*exp (-(scale L*g L t)) + 2*exp (-t) <
      exp (-0.60*t) := by
  obtain ⟨ha,hb⟩ := scale_bounds h
  have ht' : 0 < t := lt_of_lt_of_le (by norm_num) ht
  have hc : exp (-(scale L*t)) ≤ exp (-0.60*t) :=
    exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_right ha.le ht'.le])
  have hd : exp (-(scale L*g L t)) ≤ 1.25*exp (-0.60*t) := by
    have hx : 0 < scale L := lt_trans (by norm_num) ha
    have hz := mul_lt_mul_of_pos_left (h.seam_tail t).1 hx
    have he := mul_lt_mul_of_pos_left h.ell.2 hx
    have hu : -(scale L*g L t) ≤ 0.21 + -0.60*t := by
      linarith only [hz,he,hb,mul_le_mul_of_nonneg_right ha.le ht'.le]
    have he' : exp 0.21 ≤ 1.25 := exp_upper (by norm_num) (by norm_num)
      (by norm_num [ePoly])
    refine (exp_le_exp.mpr hu).trans ?_
    rw [exp_add]
    exact mul_le_mul_of_nonneg_right he' (exp_pos _).le
  have he : exp (-t) ≤ exp (-5.5) * exp (-0.60*t) := by
    rw [← exp_add,exp_le_exp]
    linarith only [ht]
  linarith only [hc,hd,he,exp_pos (-0.60*t),
    mul_lt_mul_of_pos_right tail_shift_constants.2.2 (exp_pos (-0.60*t))]

namespace Fit
variable {L r A : ℝ} {l : Pairs}

theorem E_derivative (h : Fit L l r A) (x : ℝ) :
    ∃ c : ℂ, HasDerivAt (E L l) c x ∧
      ‖c‖ ≤ 0.32*exp (-(scale L*x)) + 0.32*exp (-(scale L*g L x)) + 2*exp (-x) := by
  have hc := h.certificate
  have ha := scale_bounds hc
  have hd := hc.derivative_bounds x
  have h₁ : HasDerivAt (fun t => scale L*t) (scale L) x := by
    simpa using (hasDerivAt_id' x).const_mul (scale L)
  have h₂ := (hc.g_deriv x).differentiableAt.hasDerivAt.const_mul (scale L)
  have hp : |scale L| ≤ 1 := abs_le.mpr ⟨by linarith [ha.1],by linarith [ha.2]⟩
  have hq : |scale L*deriv (g L) x| ≤ 1 := by
    rw [abs_mul]
    exact mul_le_one₀ hp (abs_nonneg _) (abs_le.mpr ⟨by linarith [hd.1],hd.2.le⟩)
  obtain ⟨a,had,han⟩ := h.boundary_derivative (q := I) (Or.inl rfl) h₁ hp
  obtain ⟨b,hbd,hbn⟩ := h.boundary_derivative (q := -I) (Or.inr rfl) h₂ hq
  refine ⟨_,(had.fun_sub hbd).fun_add (hc.J_deriv x).ofReal_comp,?_⟩
  apply (norm_add_le _ _).trans
  rw [Complex.norm_real,Real.norm_eq_abs]
  exact add_le_add ((norm_sub_le _ _).trans (add_le_add han hbn)) (hc.Jprime_tail x).le

theorem E_derivative_symmetry (h : Fit L l r A) (x : ℝ) :
    ‖deriv (E L l) (-x)‖ = ‖deriv (E L l) x‖ := by
  obtain ⟨a,ha,_⟩ := h.E_derivative x
  obtain ⟨b,hb,_⟩ := h.E_derivative (-x)
  have hc : HasDerivAt (fun t => E L l (-t)) (star a) x := by
    have he : (fun t => E L l (-t)) = (fun t => star (E L l t)) := funext (E_neg L l)
    rw [he]
    exact ha.star
  have hd := hb.scomp x (hasDerivAt_id' x).neg
  have he := hd.unique hc
  rw [ha.deriv,hb.deriv]
  simpa using congrArg norm he

private theorem E_point_bound (h : Fit L l r A) (t : ℝ) :
    ‖E L l t‖ ≤ 0.32*exp (-(scale L*t)) + 0.32*exp (-(scale L*g L t)) + 2*exp (-t) := by
  have ha := h.boundary_value (q := I) (Or.inl rfl) (scale L*t)
  have hb := h.boundary_value (q := -I) (Or.inr rfl) (scale L*g L t)
  have hc := (h.certificate.seam_tail t).2.2
  rw [E]
  apply (norm_add_le _ _).trans
  rw [Complex.norm_real,Real.norm_eq_abs]
  refine add_le_add ?_ (by linarith only [hc,exp_pos (-t)])
  rw [← sub_sub_sub_cancel_right _ _ (B L l 1)]
  exact (norm_sub_le _ _).trans (add_le_add ha hb)

theorem residual_tail (h : Fit L l r A) {x : ℝ} (hx : 16 ≤ |x|) :
    ‖E L l x‖ < exp (-0.60*|x|) ∧ ‖deriv (E L l) x‖ < exp (-0.60*|x|) := by
  obtain ⟨c,hd,hb⟩ := h.E_derivative |x|
  have he : ‖E L l x‖ = ‖E L l |x|‖ ∧
      ‖deriv (E L l) x‖ = ‖deriv (E L l) |x|‖ := by
    rcases le_total 0 x with hx'|hx'
    · rw [abs_of_nonneg hx']
      exact ⟨rfl,rfl⟩
    · rw [abs_of_nonpos hx',E_neg,Complex.norm_conj,h.E_derivative_symmetry]
      exact ⟨rfl,rfl⟩
  rw [he.1,he.2,hd.deriv]
  have ht := tail_comparison h.certificate hx
  exact ⟨(h.E_point_bound _).trans_lt ht,hb.trans_lt ht⟩

end Fit
end TetrationEnergy.Single.Fixed

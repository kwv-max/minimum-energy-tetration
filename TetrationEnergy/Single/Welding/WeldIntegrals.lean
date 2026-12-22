import TetrationEnergy.Single.Welding.WeldKernel
import TetrationEnergy.Single.Welding.WeldPath
import TetrationEnergy.Single.Fixed.FixedIntegrals
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-! Splitting the periodic Cauchy integral on the moving graph.
The logarithmic integral uses the translated variable r=t-x. This
avoids a moving majorant when taking limits on the closed strip. -/
noncomputable section
namespace TetrationEnergy.Single.Weld
open Set Complex MeasureTheory Filter Topology Fixed
open scoped Real

variable {b : Box} {L : ℝ} {u v : Cb}

theorem ae_diff (x : ℝ) : ∀ᵐ t : ℝ, t ≠ x := by simp [ae_iff]

def linearTerm (L : ℝ) (u : ℝ → ℂ) (x t : ℝ) :=
  flip (t-x) ((J L t : ℂ) * exp (u t))

def logTerm (L : ℝ) (u : ℝ → ℂ) (x y r : ℝ) :=
  (Jprime L (x+r) : ℂ) * K (jump u x y r)

def lin (L : ℝ) (u : ℝ → ℂ) (x : ℝ) := ∫ t, linearTerm L u x t

def logPart (L : ℝ) (u : ℝ → ℂ) (x y : ℝ) := ∫ r, logTerm L u x y r

theorem linear_le (hu : mapsBox b u) (L x t : ℝ) :
    ‖linearTerm L u x t‖ ≤ |J L t| * b.M := by
  rw [linearTerm,norm_flip,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  gcongr
  exact hu.norm_exp_le t

theorem linear_int (h : Certificate L) (hu : mapsBox b u) (x : ℝ) :
    Integrable (linearTerm L u x) := by
  apply (h.J_mass.1.abs.mul_const b.M).mono' _ (ae_of_all _ (linear_le hu L x))
  have hc := (Complex.continuous_ofReal.comp h.J_continuous).mul u.continuous.cexp
  exact (hc.measurable.ite (measurableSet_le measurable_const
    (measurable_id.sub measurable_const)) hc.neg.measurable).aestronglyMeasurable

theorem lin_continuous (h : Certificate L) (hu : mapsBox b u) : Continuous (lin L u) := by
  refine continuous_iff_continuousAt.mpr fun x => continuousAt_of_dominated
    (F := linearTerm L u) (Eventually.of_forall fun s => (linear_int h hu s).1)
    (Eventually.of_forall fun s => ae_of_all _ (linear_le hu L s))
    (h.J_mass.1.abs.mul_const b.M) ?_
  filter_upwards [ae_diff x] with t ht
  unfold linearTerm flip
  rcases lt_or_gt_of_ne ht with hl|hl
  · apply (continuousAt_const (y := -((J L t:ℂ)*exp (u t)))).congr
    filter_upwards [lt_mem_nhds hl] with s hs
    exact (if_neg (not_le.mpr (sub_neg.mpr hs))).symm
  · apply (continuousAt_const (y := ((J L t:ℂ)*exp (u t)))).congr
    filter_upwards [gt_mem_nhds hl] with s hs
    exact (if_pos (sub_nonneg.mpr hs.le)).symm

theorem log_le (h : Certificate L) (hu : mapsBox b u) (x y : ℝ) :
    ∀ᵐ r : ℝ, ‖logTerm L u x y r‖ ≤ 0.091 * major b.a r := by
  filter_upwards [ae_diff 0] with r hr
  rw [logTerm,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_mul (h.Jprime_sup _).le (norm_K_le b.pos hr (jump_re hu x y r))
    (norm_nonneg _) (by norm_num)

theorem jump_meas (u : Cb) (x y : ℝ) : Measurable (jump u x y) := by
  have hc := (((path_cont u).comp ((continuous_const (y := x)).add continuous_id')).sub
    (continuous_const (y := path u x))).add (continuous_const (y := (y:ℂ)*I))
  exact hc.measurable.ite measurableSet_Ici hc.neg.measurable

theorem log_int (h : Certificate L) (hu : mapsBox b u) (x y : ℝ) :
    Integrable (logTerm L u x y) := by
  apply ((major_int b.pos).const_mul (0.091:ℝ)).mono' _ (log_le h hu x y)
  have hc := Complex.continuous_ofReal.comp (h.Jprime_continuous.comp (continuous_const (y := x) |>.add continuous_id'))
  exact (hc.measurable.mul (Complex.measurable_log.comp
    (measurable_const.sub (Complex.measurable_exp.comp (jump_meas u x y).neg)))).aestronglyMeasurable

theorem log_continuous (h : Certificate L) (hu : mapsBox b u) :
    Continuous (fun p : ℝ × ℝ => logPart L u p.1 p.2) := by
  apply continuous_of_dominated (F := fun p : ℝ × ℝ => logTerm L u p.1 p.2)
    (fun p => (log_int h hu _ _).1) (fun p => log_le h hu _ _)
    ((major_int b.pos).const_mul (0.091:ℝ))
  filter_upwards [ae_diff 0] with r hr
  refine Continuous.mul (Complex.continuous_ofReal.comp (h.Jprime_continuous.comp (continuous_fst.add (continuous_const (y := r))))) ?_
  have hp : Continuous (fun p : ℝ × ℝ => jump u p.1 p.2 r) := by
    unfold jump flip
    have ht := path_cont u
    split <;> fun_prop
  apply continuous_iff_continuousAt.mpr
  intro p
  exact (K_deriv ((mul_pos b.pos (abs_pos.mpr hr)).trans_le
    (jump_re hu p.1 p.2 r))).continuousAt.comp (f := fun p : ℝ × ℝ => jump u p.1 p.2 r) (hp.continuousAt)

theorem lin_bound (h : Certificate L) (hu : mapsBox b u) (x : ℝ) :
    ‖lin L u x‖ ≤ 0.76 * b.M := by
  refine (norm_integral_le_of_norm_le (h.J_mass.1.abs.mul_const b.M)
    (ae_of_all _ (linear_le hu L x))).trans ?_
  rw [integral_mul_const]
  exact mul_le_mul_of_nonneg_right h.J_mass.2.le b.max_pos.le

theorem lin_im_bound (h : Certificate L) (hu : mapsBox b u) (x : ℝ) :
    |(lin L u x).im| ≤ 0.76 * (b.M*b.width) := by
  have hi : (∫ t, (linearTerm L u x t).im) = (lin L u x).im :=
    integral_im (linear_int h hu x)
  rw [← hi,← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (h.J_mass.1.abs.mul_const (b.M*b.width)) ?_).trans ?_
  · apply ae_of_all
    intro t
    unfold linearTerm flip
    have hm := mul_le_mul_of_nonneg_left (hu.im_exp_le t) (abs_nonneg (J L t))
    split <;> simpa [Real.norm_eq_abs,mul_im,abs_mul] using hm
  · rw [integral_mul_const]
    exact mul_le_mul_of_nonneg_right h.J_mass.2.le (mul_nonneg b.max_pos.le b.wide)

theorem log_bound (h : Certificate L) (hu : mapsBox b u) (x y : ℝ) :
    ‖logPart L u x y‖ ≤ 0.091 * (π^2/(3*b.a)) := by
  refine (norm_integral_le_of_norm_le ((major_int b.pos).const_mul (0.091:ℝ))
    (log_le h hu x y)).trans ?_
  rw [integral_const_mul,major_mass b.pos]

theorem lin_pair (h : Certificate L) (hu : mapsBox b u) (hv : mapsBox b v) (x : ℝ) :
    ‖lin L u x - lin L v x‖ ≤ 0.76 * (b.M * ‖u-v‖) := by
  rw [lin,lin,← integral_sub (linear_int h hu x) (linear_int h hv x)]
  refine (norm_integral_le_of_norm_le (h.J_mass.1.abs.mul_const (b.M * ‖u-v‖)) ?_).trans ?_
  · apply ae_of_all
    intro t
    rw [linearTerm,linearTerm,flip_sub,norm_flip,← mul_sub,norm_mul,Complex.norm_real,
      Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (exp_dist hu hv t) (abs_nonneg _)
  · rw [integral_mul_const]
    exact mul_le_mul_of_nonneg_right h.J_mass.2.le (mul_nonneg b.max_pos.le (norm_nonneg _))

theorem log_pair (h : Certificate L) (hu : mapsBox b u) (hv : mapsBox b v) (x y : ℝ) :
    ‖logPart L u x y - logPart L v x y‖ ≤ 0.34 * (b.M / b.a * ‖u-v‖) := by
  rw [logPart,logPart,← integral_sub (log_int h hu x y) (log_int h hv x y)]
  refine (norm_integral_le_of_norm_le ((h.Jprime_mass.1.abs.comp_add_left x).mul_const
    (b.M / b.a * ‖u-v‖)) ?_).trans ?_
  · filter_upwards [ae_diff 0] with r hr
    rw [logTerm,logTerm,← mul_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    have hp := abs_pos.mpr hr
    have hb := b.pos
    apply (K_lipschitz (mul_pos hb hp) (jump_re hu x y r) (jump_re hv x y r)).trans
    apply (mul_le_mul_of_nonneg_left (jump_pair hu hv x y r) (by positivity :
      0 ≤ (b.a * |r|)⁻¹)).trans_eq
    field_simp
  · rw [integral_mul_const,integral_add_left_eq_self (fun r => |Jprime L r|)]
    exact mul_le_mul_of_nonneg_right h.Jprime_mass.2.le
      (mul_nonneg (div_nonneg b.max_pos.le b.pos.le) (norm_nonneg _))

end TetrationEnergy.Single.Weld

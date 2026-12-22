import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.NumberTheory.ZetaValues

/-! The integrable logarithmic singularity for both orientations of a
periodic conformal weld. The total mass is calculated by Tonelli. -/
noncomputable section
namespace TetrationEnergy.Single.Weld
open Set Complex MeasureTheory Filter Topology
open scoped Real

def K (z : ℂ) : ℂ := log (1 - exp (-z))

def major (a x : ℝ) : ℝ :=
  ∑' n : ℕ, Real.exp (-a * |x|) ^ n / n

variable {a : ℝ} {x : ℝ} {z w : ℂ}

theorem major_nonneg (a x : ℝ) : 0 ≤ major a x :=
  tsum_nonneg fun _ => by positivity

theorem norm_K_le (ha : 0 < a) (hx : x ≠ 0) (hz : a * |x| ≤ z.re) :
    ‖K z‖ ≤ major a x := by
  have hp : Real.exp (-a * |x|) < 1 :=
    Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (by linarith) (abs_pos.mpr hx))
  have he : ‖exp (-z)‖ ≤ Real.exp (-a * |x|) := by
    rw [norm_exp,neg_re]
    exact Real.exp_le_exp.mpr (by linarith)
  have hs := hasSum_taylorSeries_neg_log (he.trans_lt hp)
  have hb := (hasSum_taylorSeries_neg_log
    (z := (Real.exp (-a * |x|) : ℂ)) (by rwa [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)])).summable.norm
  have hb' : Summable (fun n : ℕ => Real.exp (-a * |x|)^n / n) := by
    simpa only [norm_div,norm_pow,Complex.norm_natCast,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _)] using hb
  rw [K,← norm_neg,← hs.tsum_eq]
  apply (norm_tsum_le_tsum_norm hs.summable.norm).trans
  apply hs.summable.norm.tsum_le_tsum _ hb'
  intro n
  rw [norm_div,norm_pow,Complex.norm_natCast]
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) he _) (by positivity)

theorem term_integral (ha : 0 < a) (n : ℕ) :
    (∫ x : ℝ, Real.exp (-a * |x|)^n / (n:ℝ)) = 2/a * (1/(n:ℝ)^2) := by
  by_cases h : n = 0
  · simp [h]
  have hn : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h
  simp_rw [← Real.exp_nat_mul,← mul_assoc]
  rw [integral_div,integral_comp_abs (f := fun x => Real.exp ((n:ℝ) * -a * x)),
    integral_exp_mul_Ioi (mul_neg_of_pos_of_neg hn (by linarith)) 0]
  simp only [mul_zero,Real.exp_zero]
  field_simp

theorem major_mass (ha : 0 < a) :
    (∫ x, major a x) = π^2/(3*a) := by
  let f (n : ℕ) (x : ℝ) := Real.exp (-a * |x|)^n / (n:ℝ)
  have hi : ∀ n, Integrable (f n) := by
    intro n
    by_cases h : n = 0
    · simp [h,f]
    have hn : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h
    apply Integrable.of_integral_ne_zero
    unfold f
    rw [term_integral ha]
    positivity
  have hs : HasSum (fun n => ∫ x, f n x) (π^2/(3*a)) := by
    simp_rw [f,term_integral ha]
    rw [show π^2/(3*a) = 2/a * (π^2/6) by ring]
    exact hasSum_zeta_two.mul_left (2/a)
  have hn : Summable (fun n => ∫ x, ‖f n x‖) := by
    have hp (n x) : ‖f n x‖ = f n x := by
      rw [Real.norm_eq_abs,abs_of_nonneg (by unfold f; positivity)]
    simp_rw [hp]
    exact hs.summable
  exact (integral_tsum_of_summable_integral_norm hi hn).symm.trans hs.tsum_eq

theorem major_int (ha : 0 < a) : Integrable (major a) :=
  Integrable.of_integral_ne_zero (by rw [major_mass ha]; positivity)

theorem slit_kernel (hz : 0 < z.re) : 1 - exp (-z) ∈ slitPlane := by
  have hn : ‖exp (-z)‖ < 1 := by
    rw [norm_exp,neg_re,Real.exp_lt_one_iff]; linarith
  apply mem_slitPlane_iff.mpr
  left
  rw [sub_re,one_re]
  exact sub_pos.mpr ((re_le_norm _).trans_lt hn)

theorem K_deriv (hz : 0 < z.re) : HasDerivAt K ((exp z - 1)⁻¹) z := by
  have he := ((hasDerivAt_id' z).neg.cexp.const_sub (1:ℂ)).clog (slit_kernel hz)
  unfold K
  convert! he using 1
  simp only [Pi.neg_apply, exp_neg, mul_neg, mul_one, neg_neg]
  have hn := exp_ne_zero z
  have hn' : exp z - 1 ≠ 0 := by
    refine sub_ne_zero.mpr fun h => ?_
    have hh := congrArg norm h
    rw [norm_exp,norm_one,Real.exp_eq_one_iff] at hh
    exact hz.ne' hh
  field_simp

theorem K_lipschitz (ha : 0 < a) (hz : a ≤ z.re) (hw : a ≤ w.re) :
    ‖K z - K w‖ ≤ a⁻¹ * ‖z-w‖ := by
  have hc : Convex ℝ {v : ℂ | a ≤ v.re} := convex_halfSpace_ge Complex.reLm.isLinear a
  refine hc.norm_image_sub_le_of_norm_deriv_le
    (fun v hv => (K_deriv (ha.trans_le hv)).differentiableAt) ?_ hw hz
  intro v hv
  rw [(K_deriv (ha.trans_le hv)).deriv,norm_inv]
  exact inv_anti₀ ha (by
    have hh := norm_sub_norm_le (exp v) 1
    rw [norm_exp,norm_one] at hh
    change a ≤ v.re at hv
    linarith [Real.add_one_le_exp v.re])

end TetrationEnergy.Single.Weld

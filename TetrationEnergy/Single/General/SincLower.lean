import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# A lower bound for the logarithm of the reciprocal sinc

The first two corrections to the numerator of the derivative have
nonnegative derivatives on the full interval [0,π]. This yields the
quartic estimate without an infinite product for the sine.
-/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Fixed
open Real Set Filter Topology

private theorem nonneg_from_zero {f g : ℝ → ℝ} (h₀ : f 0 = 0)
    (hd : ∀ x, HasDerivAt f (g x) x) (hg : ∀ x ∈ Icc 0 π, 0 ≤ g x) :
    ∀ x ∈ Icc 0 π, 0 ≤ f x := by
  have hm : MonotoneOn f (Icc 0 π) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
      (fun x _ => (hd x).continuousAt.continuousWithinAt)
      (fun x _ => (hd x).hasDerivWithinAt)
      (fun x hx => hg x (interior_subset hx))
  exact fun x hx => h₀.symm.trans_le (hm (left_mem_Icc.mpr pi_pos.le) hx hx.1)

private def gap (x : ℝ) := sin x - x * cos x
private def gap₂ (x : ℝ) := gap x - x^2/3 * sin x
private def gap₄ (x : ℝ) := gap₂ x - x^4/45 * sin x

private theorem gap_deriv (x : ℝ) : HasDerivAt gap (x * sin x) x :=
  ((hasDerivAt_sin x).fun_sub ((hasDerivAt_id' x).fun_mul (hasDerivAt_cos x))).congr_deriv
    (by ring)

private theorem gap₂_deriv (x : ℝ) : HasDerivAt gap₂ (x/3 * gap x) x := by
  have hd := ((hasDerivAt_id' x).pow 2).div_const 3
  refine ((gap_deriv x).fun_sub (hd.fun_mul (hasDerivAt_sin x))).congr_deriv ?_
  simp only [gap,Pi.pow_apply]
  ring

private theorem gap₄_deriv (x : ℝ) :
    HasDerivAt gap₄ (x/3 * gap₂ x + x^3/45 * gap x) x := by
  have hd := ((hasDerivAt_id' x).pow 4).div_const 45
  refine ((gap₂_deriv x).fun_sub (hd.fun_mul (hasDerivAt_sin x))).congr_deriv ?_
  simp only [gap₂,gap,Pi.pow_apply]
  ring

private theorem gap₄_nonneg : ∀ x ∈ Icc 0 π, 0 ≤ gap₄ x := by
  have h₁ := nonneg_from_zero (by simp [gap]) gap_deriv fun x hx =>
    mul_nonneg hx.1 (sin_nonneg_of_nonneg_of_le_pi hx.1 hx.2)
  have h₂ := nonneg_from_zero (by simp [gap₂,gap]) gap₂_deriv fun x hx =>
    mul_nonneg (div_nonneg hx.1 (by norm_num)) (h₁ x hx)
  refine nonneg_from_zero (by simp [gap₄,gap₂,gap]) gap₄_deriv fun x hx => ?_
  exact add_nonneg (mul_nonneg (div_nonneg hx.1 (by norm_num)) (h₂ x hx))
    (mul_nonneg (div_nonneg (pow_nonneg hx.1 _) (by norm_num)) (h₁ x hx))

theorem ell_lower_quartic {t : ℝ} (hp : 0 < t) (ht : t < π) :
    t^2/6 + t^4/180 ≤ log (t / sin t) := by
  let f (x : ℝ) := log (sinc x) + (x^2/6 + x^4/180)
  have hs (x : ℝ) (hx : x ∈ Ico 0 π) : 0 < sinc x := by
    rcases hx.1.eq_or_lt with h | h
    · rw [← h,sinc_zero]
      exact zero_lt_one
    rw [sinc_of_ne_zero h.ne']
    exact div_pos (sin_pos_of_pos_of_lt_pi h hx.2) h
  have hd (x : ℝ) (hx : x ∈ Ioo 0 π) : HasDerivAt f (-gap₄ x / (x*sin x)) x := by
    have hx₀ := hx.1
    have hy := sin_pos_of_mem_Ioo hx
    have hl := ((hasDerivAt_sin x).fun_div (hasDerivAt_id' x) hx₀.ne').log (div_pos hy hx₀).ne'
    have hi := (((hasDerivAt_id' x).pow 2).div_const 6).fun_add
      (((hasDerivAt_id' x).pow 4).div_const 180)
    have he : f =ᶠ[𝓝 x] (fun y => log (sin y/y) + (y^2/6 + y^4/180)) := by
      filter_upwards [lt_mem_nhds hx₀] with y hy
      simp [f,sinc_of_ne_zero hy.ne']
    refine ((hl.fun_add hi).congr_of_eventuallyEq he).congr_deriv ?_
    unfold gap₄ gap₂ gap
    field_simp
    ring
  have hm : AntitoneOn f (Ico 0 π) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ico _ _)
    · exact (continuous_sinc.continuousOn.log (fun x hx => (hs x hx).ne')).add (by fun_prop)
    · rw [interior_Ico]
      exact fun x hx => (hd x hx).differentiableAt.differentiableWithinAt
    rw [interior_Ico]
    intro x hx
    rw [(hd x hx).deriv]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (gap₄_nonneg x (Ioo_subset_Icc_self hx)))
      (mul_pos hx.1 (sin_pos_of_mem_Ioo hx)).le
  have h := hm (left_mem_Ico.mpr pi_pos) ⟨hp.le,ht⟩ hp.le
  have he : log (sinc t) = -log (t / sin t) := by
    rw [sinc_of_ne_zero hp.ne',← log_inv,inv_div]
  simpa [f,he] using h

end TetrationEnergy.Single.Fixed

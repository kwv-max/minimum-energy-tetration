import TetrationEnergy.Single.Certificates.CertRate
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Jensen

/-! A rigorous mesh interpolation inequality. A quadratic correction
makes each scalar projection of the derivative convex, giving a factor
of 1/8 times the square of the mesh spacing. -/

set_option autoImplicit false
namespace TetrationEnergy.Single.Fixed.Cert
open Real
open Complex (I)

open Set MeasureTheory
open scoped ComplexConjugate

variable {f : ℝ → ℂ} {s t c d u z : ℝ}

private theorem proj_bound (A : Third f) (v : ℂ)
    (h : ∀ x ∈ Icc s t, ‖A.t x‖ ≤ c) :
    ConvexOn ℝ (Icc s t) (fun x => (v*A.d x).re + (‖v‖*c/2)*(x-s)*(x-t)) := by
  let k := ‖v‖*c/2
  let g (x : ℝ) := (v*A.d x).re + k*(x-s)*(x-t)
  let a (x : ℝ) := (v*A.e x).re + k*(2*x-s-t)
  let b (x : ℝ) := (v*A.t x).re + 2*k
  have hg (x : ℝ) : HasDerivAt g (a x) x := by
    have hu := Complex.reCLM.hasFDerivAt.comp_hasDerivAt x ((A.second x).const_mul v)
    have hw := (((hasDerivAt_id' x).sub_const s).const_mul k).fun_mul
      ((hasDerivAt_id' x).sub_const t)
    refine (hu.fun_add hw).congr_deriv ?_
    simp only [a,Complex.reCLM_apply]
    ring
  have ha (x : ℝ) : HasDerivAt a (b x) x := by
    have hu := Complex.reCLM.hasFDerivAt.comp_hasDerivAt x ((A.third x).const_mul v)
    have hw := ((((hasDerivAt_id' x).const_mul 2).sub_const s).sub_const t).const_mul k
    refine (hu.fun_add hw).congr_deriv ?_
    simp only [b,Complex.reCLM_apply]
    ring
  refine convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc s t)
    (fun x _ => (hg x).continuousAt.continuousWithinAt)
    (fun x _ => (hg x).hasDerivWithinAt) (fun x _ => (ha x).hasDerivWithinAt) ?_
  intro x hx
  have hl := (abs_le.mp (Complex.abs_re_le_norm (v*A.t x))).1
  rw [norm_mul] at hl
  unfold b k
  linarith only [hl,mul_le_mul_of_nonneg_left (h x (interior_subset hx)) (norm_nonneg v)]

theorem derivative_between (A : Third f) (hc : 0 ≤ c)
    (h : ∀ x ∈ Icc s t, ‖A.t x‖ ≤ c)
    (hs : ‖A.d s‖ ≤ d) (ht : ‖A.d t‖ ≤ d) {x : ℝ} (hx : x ∈ Icc s t) :
    ‖A.d x‖ ≤ d+c*(t-s)^2/8 := by
  have hst := hx.1.trans hx.2
  have hn : 0 ≤ d := (norm_nonneg _).trans hs
  rcases (norm_nonneg (A.d x)).eq_or_lt with h₀|h₀
  · rw [← h₀]
    positivity
  let v := conj (A.d x)
  have he := (proj_bound A v h).le_max_of_mem_Icc
    (left_mem_Icc.mpr hst) (right_mem_Icc.mpr hst) hx
  simp only [sub_self,mul_zero,zero_mul,add_zero] at he
  have hf (y : ℝ) (hy : ‖A.d y‖ ≤ d) : (v*A.d y).re ≤ ‖v‖*d := by
    apply (Complex.re_le_norm _).trans
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left hy (norm_nonneg _)
  have hg := he.trans (max_le (hf s hs) (hf t ht))
  have hi : (v*A.d x).re = ‖A.d x‖^2 := by
    rw [Complex.sq_norm]
    simp [v,Complex.normSq_apply,Complex.mul_re]
  have hv : ‖v‖ = ‖A.d x‖ := Complex.norm_conj _
  rw [hi,hv] at hg
  apply le_of_mul_le_mul_left _ h₀
  linarith only [hg,mul_nonneg (mul_nonneg h₀.le hc) (sq_nonneg (2*x-s-t))]

private theorem value_between (A : Third f) (h : ∀ x ∈ Icc s t, ‖A.d x‖ ≤ d)
    (hs : ‖f s‖ ≤ u) (ht : ‖f t‖ ≤ u) {x : ℝ} (hx : x ∈ Icc s t) :
    ‖f x‖ ≤ u+d*(t-s)/2 := by
  have hst := hx.1.trans hx.2
  have hd (y : ℝ) (hy : y ∈ Icc s t) : ‖deriv f y‖ ≤ d := by
    rw [A.first_eq]
    exact h y hy
  have hn (y : ℝ) (hy : y ∈ Icc s t) (hu : ‖f y‖ ≤ u) : ‖f x‖ ≤ d*|x-y|+u := by
    have ha := (convex_Icc s t).norm_image_sub_le_of_norm_deriv_le
      (fun y _ => (A.first y).differentiableAt) hd hy hx
    rw [Real.norm_eq_abs] at ha
    exact (norm_le_norm_sub_add (f x) (f y)).trans (add_le_add ha hu)
  have hl := hn s (left_mem_Icc.mpr hst) hs
  have hr := hn t (right_mem_Icc.mpr hst) ht
  rw [abs_of_nonneg (sub_nonneg.mpr hx.1)] at hl
  rw [abs_of_nonpos (sub_nonpos.mpr hx.2)] at hr
  linarith only [hl,hr]

theorem panel_between (A : Third f) (hst : s ≤ t) (hc : 0 ≤ c)
    (h : ∀ x ∈ Icc s t, ‖A.t x‖ ≤ c)
    (hs : ‖f s‖ ≤ u ∧ ‖A.d s‖ ≤ d) (ht : ‖f t‖ ≤ u ∧ ‖A.d t‖ ≤ d)
    (hd : d+c*(t-s)^2/8 < 0.002) (hu : u+(d+c*(t-s)^2/8)*(t-s)/2 ≤ z)
    (hz : z < 0.0005) : Panel f s t ((t-s)*z) := by
  have hm (x : ℝ) (hx : x ∈ Icc s t) := derivative_between A hc h hs.2 ht.2 hx
  have hn (x : ℝ) (hx : x ∈ Icc s t) := (value_between A hm hs.1 ht.1 hx).trans hu
  constructor
  · intro x hx
    rw [A.first_eq]
    exact ⟨(hn x hx).trans_lt hz,(hm x hx).trans_lt hd⟩
  have hf : Continuous f := continuous_iff_continuousAt.mpr fun x => (A.first x).continuousAt
  have hi := intervalIntegral.integral_mono_on (μ := volume) hst
    (hf.norm.intervalIntegrable _ _) intervalIntegrable_const hn
  rwa [intervalIntegral.integral_const,smul_eq_mul] at hi

end TetrationEnergy.Single.Fixed.Cert


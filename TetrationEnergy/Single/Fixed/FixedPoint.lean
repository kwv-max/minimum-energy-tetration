import TetrationEnergy.Single.Fixed.FixedCoordinate
import TetrationEnergy.Single.Fixed.FixedPanels
import TetrationEnergy.Single.Boundary
import TetrationEnergy.WeldingRate
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-! Principal fixed points for bases 2 and e.
Use `Fixed.two` or `Fixed.e` for a certificate. With these, the shift
parameters in the Fourier inequality require no further assumptions.

The real seam is certified globally. The two polynomials are calibrated and
their residuals have certified exponential tails. Their central residual
estimate is separated as a finite-panel hypothesis in `FixedPanels`. -/

set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Fixed
open Real Welding Filter Set
open scoped ComplexConjugate

namespace Certificate
variable {L : ℝ}

theorem derivative_at_fixed (h : Certificate L) :
    HasDerivAt (fun z : ℂ => Complex.exp ((L : ℂ)*z)) ((L : ℂ)*P L) (P L) := by
  refine (((hasDerivAt_id' (P L)).const_mul (L : ℂ)).cexp).congr_deriv ?_
  rw [h.root.fixed,mul_one,mul_comm]

theorem conjugate_fixed (h : Certificate L) : Complex.exp ((L : ℂ)*conj (P L)) = conj (P L) := by
  simpa [← Complex.exp_conj] using congrArg (conj : ℂ → ℂ) h.root.fixed

theorem g_analytic (h : Certificate L) (t : ℝ) : AnalyticAt ℝ (g L) t := by
  have hp : AnalyticAt ℝ p t := by
    unfold p
    exact analyticAt_rexp.div (analyticAt_const.add analyticAt_rexp)
      (show 1+exp t ≠ 0 by positivity)
  have ha : AnalyticAt ℝ (a L) t := analyticAt_const.mul hp
  have hb : AnalyticAt ℝ (b L) t := analyticAt_const.mul (analyticAt_const.sub hp)
  exact ((Real.analyticAt_sin.comp ha).div (Real.analyticAt_sin.comp hb)
    (h.b_sin t).ne').log (div_pos (h.a_sin t) (h.b_sin t))

theorem g_bijective (h : Certificate L) : Function.Bijective (g L) := by
  have hg : StrictMono (g L) := strictMono_of_deriv_pos
    (fun t => lt_trans (by norm_num) (h.derivative_bounds t).1)
  refine ⟨hg.injective,?_⟩
  intro y
  let t := |y| + ℓ L
  have ht : 0 ≤ t := add_nonneg (abs_nonneg _) (le_trans (by norm_num) h.ell.1.le)
  have hk : |y| < g L t := by
    have he := (h.seam_tail t).1
    dsimp only [t] at he ⊢
    linarith only [he]
  have hy : y ∈ Icc (g L (-t)) (g L t) := by
    rw [g_odd]
    exact ⟨(abs_lt.mp hk).1.le,(abs_lt.mp hk).2.le⟩
  obtain ⟨x,_,hx⟩ := intermediate_value_Icc (neg_le_self ht)
    (show ContinuousOn (g L) (Icc (-t) t) from
      fun x _ => (h.g_deriv x).continuousAt.continuousWithinAt) hy
  exact ⟨x,hx⟩

theorem vertical_segment (h : Certificate L) :
    Set.range (fun t : ℝ => J₀ L t) = {z : ℂ | z.re = m L ∧ |z.im| < Y L} := by
  have hy : 0 < Y L := zero_lt_one.trans h.Y_range.1
  have hi (x : ℝ) : (J₀ L x).re = m L ∧ (J₀ L x).im = Y L*(1-2*p x) := by
    simp [coordinate_real,Complex.mul_re,Complex.mul_im]
  ext z
  constructor
  · rintro ⟨t,rfl⟩
    refine ⟨(hi t).1,?_⟩
    rw [(hi t).2,abs_lt]
    constructor <;> linarith only [mul_pos hy (p_pos t),mul_pos hy (q_pos t)]
  · rintro ⟨he,hz⟩
    have h₁ := sub_pos.mpr (abs_lt.mp hz).2
    have h₂ : 0 < Y L + z.im := by linarith only [(abs_lt.mp hz).1]
    let t := log ((Y L-z.im)/(Y L+z.im))
    have hp : p t = (Y L-z.im)/(2*Y L) := by
      rw [p,show exp t = _ from exp_log (div_pos h₁ h₂)]
      field_simp
      ring
    refine ⟨t,Complex.ext ((hi t).1.trans he.symm) ?_⟩
    rw [(hi t).2,hp]
    field_simp
    ring

/-- The exponent used in the radial estimate, computed with the principal
complex logarithm of the actual multiplier. -/
theorem end_exponent (h : Certificate L) :
    (((2*π : ℂ)*Complex.I) / (Λ L / β L)).re = ν L - 1 :=
  Welding.end_exponent h.lambda_ne

/-- Real and imaginary parts of the exact shift in the welded coordinate. -/
theorem shift_eq (L s : ℝ) : shift (u L) (δ L) s =
    Complex.exp ((-1 + (s : ℂ)*Complex.I) * (Λ L / β L)) := by
  apply Complex.ext
  · simp [shift, u, δ, Complex.exp_re, Complex.mul_re, Complex.mul_im]
    ring_nf
  · simp [shift, u, δ, Complex.exp_im, Complex.mul_re, Complex.mul_im]
    ring_nf

theorem exact_mode (h : Certificate L) (s : ℝ) (z : ℂ) :
    let Q := Complex.exp ((-1 + (s : ℂ)*Complex.I) * (Λ L / β L))
    let t : ℂ := exp (-π*s)
    traceMass z (Q*z) (t*z) (t*(Q*z)) ≤ 50 * traceEnergy z (Q*z) (t*z) (t*(Q*z)) := by
  rw [← shift_eq]
  exact Welding.exact_mode h.horizontal.1.le h.horizontal.2.le h.vertical.1.le h.vertical.2.le s z

/-- What remains for the strip estimate once the exact values of the shift
have been fixed. This implication still requires the four trace estimates. -/
theorem strip_estimates (h : Certificate L) {κ a C : ℝ} {N : Gauge} (ha : 0 < a) (hc : 0 < C)
    (hm : ∀ᶠ n : ℕ in atTop, ∀ d : Data n, d.Glued L →
      ∀ M : ℝ, (∀ x ∈ Icc (0:ℝ) 1, |d.left x| ≤ M) →
      ModeBounds (u L) (δ L) a C (N n d) (cost κ d) M) :
    StripEstimates L κ N :=
  ⟨u L, δ L, a, C, h.horizontal.1.le, h.horizontal.2.le, h.vertical.1.le, h.vertical.2.le,
    ha, hc, hm⟩

end Certificate
end TetrationEnergy.Single.Fixed

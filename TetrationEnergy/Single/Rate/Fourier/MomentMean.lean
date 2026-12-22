import TetrationEnergy.Single.Rate.Fourier.MomentShift
import TetrationEnergy.Single.Rate.Fourier.PairMoment

/-! Subtracting the holomorphic part leaves the full-circle moment unchanged.
The order n+1 gives vanishing at zero even in the case n = 0. -/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Rate
open Set Filter Topology Real MeasureTheory Metric Strip
open Complex (I)
open scoped ComplexConjugate
variable {T d ν a b y c K : ℝ} {S M E A : ℂ → ℂ}

def holMoment (T : ℝ) (M A : ℂ → ℂ) (n : ℕ) (z : ℂ) : ℂ :=
  z^(n+1) * M z / Contour.root T z * A z

def remainderMoment (T : ℝ) (S M A : ℂ → ℂ) (n : ℕ) (t : ℝ) : ℂ :=
  moment T S A n t - holMoment T M A n (circleMap 0 1 t)

private theorem holMoment_control (hd : 1/2 ≤ d) (hM : CornerControl T 1 M)
    (ha : CornerControl T (1/2-d) A) (n : ℕ) :
    CornerControl T (1-2*d) (holMoment T M A n) := by
  have hh := (control_weaken hM (by linarith : 1-d ≤ 1)).continuousOn_mul
    (show ContinuousOn (fun z : ℂ => z^(n+1)) (closedBall 0 1) by fun_prop)
  have h := Contour.control_mul (Contour.control_mul hh (Contour.control_inv_root T)) ha
  rw [show 1-d + -(1/2) + (1/2-d) = 1-2*d by ring] at h
  exact h.congr (fun z _ => by dsimp only [holMoment]; rw [div_eq_mul_inv])

private theorem holMoment_diff (T : ℝ) (hM : DifferentiableOn ℂ M disk)
    (hA : DifferentiableOn ℂ A disk) (n : ℕ) :
    DifferentiableOn ℂ (holMoment T M A n) disk := by
  have hr : DifferentiableOn ℂ (Contour.root T) disk :=
    fun _ hz => (Contour.root_diff (ball_subset_away T hz)).differentiableWithinAt
  exact (((show DifferentiableOn ℂ (fun z : ℂ => z^(n+1)) disk by fun_prop).mul hM).div
    hr (fun z _ => Contour.root_ne T z)).mul hA

theorem moment_eq_remainders (hT : T ∈ Ioo 0 π) (hd : 1/2 ≤ d) (hd' : d < 1)
    (hS : CornerControl T (1-d) S) (hM : DifferentiableOn ℂ M disk) (hm : CornerControl T 1 M)
    (hA : DifferentiableOn ℂ A disk) (ha : CornerControl T (1/2-d) A) (n : ℕ) :
    (∫ t in (-T)..(2*π-T), moment T S A n t) =
      (∫ t in (-T)..T, remainderMoment T S M A n t) +
        ∫ t in T..(2*π-T), remainderMoment T S M A n t := by
  have hc := holMoment_control hd hm ha n
  have hz := Contour.control_mean_zero hc hT (by linarith) (by linarith)
    (holMoment_diff T hM hA n) (by simp [holMoment])
  have hr := Contour.control_interval hc hT (by linarith)
    (by linarith [hT.1] : -T ≤ T) (fun _ ht => Contour.right_away hT ht)
  have hl := Contour.control_interval hc hT (by linarith)
    (by linarith [hT.2] : T ≤ 2*π-T) (fun _ ht => Contour.left_away hT ht)
  obtain ⟨jr,jl⟩ := pair_moment_integrable hT hd' hS ha n
  unfold remainderMoment
  rw [intervalIntegral.integral_add_adjacent_intervals (jr.sub hr) (jl.sub hl),
    intervalIntegral.integral_sub (jr.trans jl) (hr.trans hl),hz,sub_zero]

end TetrationEnergy.Single.Rate


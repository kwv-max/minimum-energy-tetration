import TetrationEnergy.Single.Welding.WeldFixed
import TetrationEnergy.Single.Fixed.FixedConstants

/-! Numerical bounds for both orientations, uniform in the two
certified bases. All endpoints in this file are rational. -/
noncomputable section
namespace TetrationEnergy.Single.Weld
open Fixed Real

variable {L : ℝ}

def outer : Box where
  lo := 0
  hi := 0.30
  width := 0.132
  a := 0.98
  M := 1.35
  ordered := by norm_num
  wide := by norm_num
  pos := by norm_num
  floor := by norm_num
  ceil := exp_upper (by norm_num) (by norm_num) (by norm_num [ePoly])

theorem outer_bounds (h : Certificate L) : Bounds outer (h₀ L) := by
  have hp := h.height_constant
  have h₁ : 0.76*1.35/(4*π) < 0.0817 := by
    rw [mul_comm]; exact linear_bound.2
  have h₂ : π * 0.091 / (6*0.98) < 0.0487 := by
    rw [div_lt_iff₀ (by norm_num)]
    linarith only [pi_lt_d4]
  have hr : outer.realErr ≤ 0.06 := by
    change (0.76*(1.35*0.132)/2 + 0.091*(π^2/(3*0.98)))/(2*π) ≤ 0.06
    rw [show (0.76*(1.35*0.132)/2 + 0.091*(π^2/(3*0.98)))/(2*π) =
        0.132*(0.76*1.35/(4*π)) + π*0.091/(6*0.98) by field_simp; ring]
    linarith only [h₁,h₂]
  refine ⟨?_,?_,?_,?_⟩
  · change 0 ≤ _
    linarith [hp.1]
  · change _ ≤ 0.30
    linarith [hp.2]
  · have hh : outer.imagErr = imagError := by
      unfold Box.imagErr imagError Fixed.linearTerm
      dsimp [outer]
      field_simp
      ring
    rw [hh]
    exact imag_error_bound.le.trans (by norm_num [outer])
  · have hh : outer.ratio = contraction := by
      unfold Box.ratio contraction Fixed.linearTerm
      dsimp [outer]
      ring
    rw [hh]
    exact contraction_bound.trans (by norm_num)

def innerHeight (L : ℝ) := log (2*π/‖Λ L‖)

theorem lambda_bounds (h : Certificate L) : 1.099 < ‖Λ L‖ ∧ ‖Λ L‖ < 1.38 := by
  have hs : ‖Λ L‖^2 = ℓ L^2 + θ L^2 := by
    rw [Complex.sq_norm,Complex.normSq_apply]
    simp [Λ,pow_two]
  have hn := norm_nonneg (Λ L)
  obtain ⟨hl,hL⟩ := h.ell
  obtain ⟨ht,hT⟩ := h.theta
  constructor
  · nlinarith [sq_nonneg (ℓ L-0.205),sq_nonneg (θ L-1.08)]
  · nlinarith [mul_pos (by linarith : 0 < 0.319 + ℓ L) (sub_pos.mpr hL),
      mul_pos (by linarith : 0 < 1.338 + θ L) (sub_pos.mpr hT)]

theorem inner_height_bounds (h : Certificate L) :
    4.55 ≤ exp (innerHeight L) ∧ exp (innerHeight L) ≤ 5.72 := by
  obtain ⟨hl,hu⟩ := lambda_bounds h
  have hp : 0 < ‖Λ L‖ := by linarith
  rw [innerHeight,exp_log (by positivity)]
  exact ⟨(le_div_iff₀ hp).mpr (by linarith only [pi_gt_d4,hu]),
    (div_le_iff₀ hp).mpr (by linarith only [pi_lt_d4,hl])⟩

def inner (h : Certificate L) : Box where
  lo := innerHeight L - 0.33
  hi := innerHeight L + 0.24
  width := 0.47
  a := 2.8
  M := 7.3
  ordered := by linarith
  wide := by norm_num
  pos := by norm_num
  floor := by
    have he : exp 0.33 ≤ 1.40 :=
      exp_upper (by norm_num) (by norm_num) (by norm_num [ePoly])
    rw [exp_sub,div_mul_eq_mul_div,le_div_iff₀ (exp_pos _)]
    linarith only [he,(inner_height_bounds h).1]
  ceil := by
    have he : exp 0.24 ≤ 1.272 :=
      exp_upper (by norm_num) (by norm_num) (by norm_num [ePoly])
    rw [exp_add]
    exact (mul_le_mul (inner_height_bounds h).2 he (exp_pos _).le
      (by norm_num)).trans (by norm_num)

theorem inner_bounds (h : Certificate L) : Bounds (inner h) (innerHeight L) := by
  have hp : π^2 ≤ 10 := by nlinarith only [pi_pos, pi_lt_d4]
  have hr : (inner h).realErr ≤ 0.24 := by
    dsimp [Box.realErr,inner]
    rw [div_le_iff₀ (by positivity)]
    norm_num
    linarith only [hp,pi_gt_d4]
  refine ⟨?_,?_,?_,?_⟩
  · change innerHeight L - 0.33 ≤ _
    linarith only [hr]
  · exact add_le_add_right hr _
  · dsimp [Box.imagErr,inner]
    rw [div_le_iff₀ (by positivity)]
    norm_num
    linarith only [hp,pi_gt_d4]
  · dsimp [Box.ratio,inner]
    rw [div_lt_iff₀ (by positivity)]
    linarith only [pi_gt_d4]

theorem outer_solution (h : Certificate L) :
    ∃! u : Cb, Solves outer L (h₀ L) 1 u :=
  unique_solution h abs_one (outer_bounds h)

theorem inner_solution (h : Certificate L) :
    ∃! u : Cb, Solves (inner h) L (innerHeight L) (-1) u :=
  unique_solution h (by norm_num) (inner_bounds h)

end TetrationEnergy.Single.Weld

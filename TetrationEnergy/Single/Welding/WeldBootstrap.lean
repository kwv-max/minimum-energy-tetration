import TetrationEnergy.Single.Welding.WeldAperture
import TetrationEnergy.Single.Welding.WeldInputs

/-! Two applications of the real mass identity. The improved lower
bound for the speed gives the second, sharper angle bound. -/
noncomputable section
namespace TetrationEnergy.Single.Weld
open Set Fixed Real

variable {L lo hi α j d a A B low top high a' : ℝ} {u : Cb}

structure Tight (L : ℝ) (u : Cb) (B A low top high a : ℝ) : Prop where
  angle : ∀ x y, |(H L (h₀ L) 1 u x y).im| ≤ B
  slant : Slant A u
  lower : ∀ x, low ≤ (u x).re
  ceil : ∀ x, (u x).re ≤ top
  upper : ∀ x, (u x).re + J L x ≤ high
  steep : Steep a u

theorem Slant.mono (h : Slant A u) (hab : A ≤ B)
    (hu : mapsBox outer u) : Slant B u := fun t =>
  (h t).trans (mul_le_mul_of_nonneg_right hab (outer.pos.le.trans (hu.re_exp_ge t)))

private theorem bootstrap (h : Inputs L lo hi α j d)
    (hu : Solves outer L (h₀ L) 1 u) (hst : Steep a u)
    (ha : 0 < a) (hA : 0 ≤ A)
    (hB : α + 3.1416*d/(6*a) ≤ B)
    (hsl : B ≤ A*(1-B^2/2)) (hp : 0 < 1-B^2/2)
    (hlo : low ≤ lo-j/2-A*(j/3.1415))
    (ht : hi+A*(α+j/3.1415) ≤ top)
    (hhi : hi+j/2+A*(α+j/3.1415) ≤ high)
    (he : a'/(1-B^2/2) ≤ exp low) : Tight L u B A low top high a' := by
  have hb (x y : ℝ) : |(H L (h₀ L) 1 u x y).im| ≤ B := by
    refine (refined_angle h.cert hu ha h.slope hst.floor x y).trans
      (le_trans (add_le_add h.angle ?_) hB)
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right pi_lt_d4.le ((abs_nonneg _).trans (h.slope 0)))
      (by positivity)
  have hb' (x : ℝ) : |(u x).im| ≤ B := by
    conv_lhs => rw [← hu.2 x]
    exact hb x 0
  have hc (x : ℝ) : 1-B^2/2 ≤ cos (u x).im := by
    have hs := sq_le_sq.mpr ((hb' x).trans (le_abs_self _))
    linarith only [hs,one_sub_sq_div_two_le_cos (x := (u x).im)]
  have hs : Slant A u := by
    intro x
    rw [Complex.exp_im,Complex.exp_re,abs_mul,abs_of_pos (exp_pos _),mul_left_comm A]
    exact mul_le_mul_of_nonneg_left
      (((abs_sin_le_abs.trans (hb' x)).trans hsl).trans (mul_le_mul_of_nonneg_left (hc x) hA))
      (exp_pos _).le
  have hj : J L 0/π ≤ j/3.1415 :=
    (div_le_div_of_nonneg_right h.jump pi_pos.le).trans
      (div_le_div_of_nonneg_left ((h.cert.J_pos 0).le.trans h.jump) (by norm_num) pi_gt_d4.le)
  have hlow (x : ℝ) : low ≤ (u x).re := by
    refine le_trans ?_ (seam_bounds h.cert hu hs x).1
    rw [mul_div_assoc]
    linarith only [hlo,h.height.1,(h.cert.J_bounds x).2.1.trans h.jump,
      mul_le_mul_of_nonneg_left hj hA]
  refine ⟨hb,hs,hlow,?_,?_,?_⟩
  · intro x
    linarith only [(seam_bounds h.cert hu hs x).2,h.cert.J_pos x,h.height.2,
      mul_le_mul_of_nonneg_left (add_le_add h.angle hj) hA,ht]
  · intro x
    linarith only [(seam_bounds h.cert hu hs x).2,(h.cert.J_bounds x).2.1.trans h.jump,h.height.2,
      mul_le_mul_of_nonneg_left (add_le_add h.angle hj) hA,hhi]
  · intro x
    rw [Complex.exp_re]
    exact ((div_le_iff₀ hp).mp he).trans
      (mul_le_mul (exp_le_exp.mpr (hlow x)) (hc x) hp.le (exp_pos _).le)

theorem tight_two (hu : Solves outer (log 2) (h₀ (log 2)) 1 u) :
    Tight (log 2) u 0.05925 0.0594 0.1341 0.19344 0.2464 1.14 := by
  have first : Tight (log 2) u 0.0625 0.0627 0.134 0.1937 0.2466 1.14 := by
    refine bootstrap inputs_two hu (a := 0.98) hu.1.re_exp_ge ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals first | apply exp_lower <;> norm_num [ePoly] | norm_num
  refine bootstrap inputs_two hu first.steep ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals first | apply exp_lower <;> norm_num [ePoly] | norm_num

theorem tight_e (hu : Solves outer 1 (h₀ 1) 1 u) :
    Tight 1 u 0.09694 0.0974 0.1486 0.24872 0.3322 1.15 := by
  have first : Tight 1 u 0.1026 0.1032 0.1482 0.2494 0.333 1.15 := by
    refine bootstrap inputs_e hu (a := 0.98) hu.1.re_exp_ge ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals first | apply exp_lower <;> norm_num [ePoly] | norm_num
  refine bootstrap inputs_e hu first.steep ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals first | apply exp_lower <;> norm_num [ePoly] | norm_num

end TetrationEnergy.Single.Weld

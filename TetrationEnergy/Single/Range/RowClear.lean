import TetrationEnergy.Single.Range.Row
import TetrationEnergy.Single.Range.Contour

/-!
# Rational checks for the contour of a single angular interval

The distance from the span interval to π/2 controls the largest possible
sine. The same bound enters the principal part and the endpoint test.
-/

set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.RangeProof
open Set Real Fixed

/-- Rational inequalities sufficient for the contour and both endpoint bounds. -/
structure ClearOK (p : Row) : Prop where
  span_lo : 1.294 ≤ p.TL
  span_hi : p.TU ≤ 1.715
  slope : 1.18 ≤ p.dL
  first_lo : 0 ≤ p.r
  first_hi : p.r ≤ 0.031
  second : 0 ≤ p.s
  height : 1.32 ≤ p.yl
  center : p.mh ≤ 0.83
  sine :
    let z := max 0 (max (3.1415926535/2 - p.TU) (p.TL - 3.1415926536/2))
    1 - z^2/2 + z^4/24 ≤ p.smt
  principal : 0.084 + 0.04/p.dL ≤ p.dL^2/p.smt^2 - 1 -
    (max p.mh (1-p.ml))^2/p.yl^2 - (p.dL^2-1)/3
  signed : 8*p.s/p.dL + 4*(0.3*p.r + 8*p.r^2 + (p.r/p.dL)^2) <
    p.dL^2/p.smt^2 - 1 - (max p.mh (1-p.ml))^2/p.yl^2 - (p.dL^2-1)/3
  endpoint : 1 + 1.25*((p.mh^2 + p.yh^2 + 1.4^2)/(2*1.4)) ≤
    (p.yl*p.dL/p.smt - 0.03)^2

private theorem cos_quartic {z : ℝ} (hz : z ∈ Icc (0 : ℝ) 1) :
    cos z ≤ 1 - z^2/2 + z^4/24 := by
  have h : 0 ≤ z/2 := div_nonneg hz.1 (by norm_num)
  have hh : 0 ≤ z/2 - (z/2)^3/6 := by
    have hq := pow_le_pow_left₀ hz.1 hz.2 2
    linarith only [mul_le_mul_of_nonneg_right hq hz.1, hz.1]
  have hc := cos_two_mul_eq_one_sub (z/2)
  rw [mul_div_cancel₀ _ two_ne_zero] at hc
  linarith only [hc, pow_le_pow_left₀ hh (sin_ge_sub_cube h) 2, pow_nonneg hz.1 6]

private theorem ClearOK.sin_upper {T : ℝ} {p : Row} (v : ClearOK p)
    (hT : T ∈ Icc p.TL p.TU) : sin T ≤ p.smt := by
  let z := max 0 (max (3.1415926535/2 - p.TU) (p.TL - 3.1415926536/2))
  have hz : 0 ≤ z := le_max_left _ _
  have hl : z ≤ |π/2-T| := by
    refine max_le (abs_nonneg _) (max_le ?_ ?_)
    · exact le_trans (by linarith only [hT.2, Box.pi.lo]) (le_abs_self _)
    · exact le_trans (by linarith only [hT.1, Box.pi.hi]) (neg_le_abs _)
  have hu : |π/2-T| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith only [hT.1, hT.2, v.span_lo, v.span_hi, Box.pi.lo, Box.pi.hi]
  have h := cos_le_cos_of_nonneg_of_le_pi hz (hu.trans (by linarith [pi_gt_three])) hl
  rw [cos_abs, cos_pi_div_two_sub] at h
  exact h.trans ((cos_quartic ⟨hz, hl.trans hu⟩).trans v.sine)

theorem ClearOK.run {L T d : ℝ} {p : Row} (v : ClearOK p) (h : Fixed.Certificate L)
    (hm : m L ∈ Icc p.ml p.mh) (hy : Y L ∈ Icc p.yl p.yh)
    (hT : T ∈ Icc p.TL p.TU) (hd : p.dL ≤ d) :
    ∃ C μ, Contour.SignedData T d (m L) (Y L) p.dL C p.r p.s μ ∧
      (Maps.gauge (P L) ≤ Y L*d/sin T - 0.12 ∧ ‖P L‖ ≤ 1.78 ∧
        1 + 1.25*‖P L‖ ≤ (Y L*d/sin T - 0.03)^2) := by
  have ht : T ∈ Icc 1.294 1.715 := ⟨v.span_lo.trans hT.1, hT.2.trans v.span_hi⟩
  have hs : 0 < sin T := sin_pos_of_pos_of_lt_pi (by linarith only [ht.1])
    (by linarith only [ht.2, pi_gt_three])
  have hu := v.sin_upper hT
  have hyl : 0 < p.yl := by linarith only [v.height]
  have hD : 0 < p.dL := by linarith only [v.slope]
  have hM : max (m L) (1-m L) ≤ max p.mh (1-p.ml) :=
    max_le_max hm.2 (sub_le_sub le_rfl hm.1)
  have hq := div_le_div₀ (sq_nonneg _) (pow_le_pow_left₀
    (h.m_range.1.le.trans (le_max_left _ _)) hM 2)
    (sq_pos_of_pos hyl) (pow_le_pow_left₀ hyl.le hy.1 2)
  have hp : p.dL^2/p.smt^2 - 1 - (max p.mh (1-p.ml))^2/p.yl^2 - (p.dL^2-1)/3 ≤
      p.dL^2/sin T^2 - 1 - (max (m L) (1-m L))^2/Y L^2 - (p.dL^2-1)/3 := by
    have hc := div_le_div_of_nonneg_left (sq_nonneg p.dL) (sq_pos_of_pos hs)
      (pow_le_pow_left₀ hs.le hu 2)
    linarith only [hc, hq]
  refine clearance h ht v.slope hd v.first_lo v.first_hi v.second
    (v.height.trans hy.1) (hm.2.trans v.center) (v.principal.trans hp) (v.signed.trans_le hp) ?_
  have hk := div_le_div₀ (mul_nonneg (hyl.le.trans hy.1) hD.le)
    (mul_le_mul_of_nonneg_right hy.1 hD.le) hs hu
  have hk₀ : 0 ≤ p.yl*p.dL/p.smt := div_nonneg (mul_nonneg hyl.le hD.le) (hs.le.trans hu)
  have hk₁ : 1 ≤ Y L*p.dL/sin T := by
    rw [le_div_iff₀ hs, one_mul]
    exact (sin_le_one T).trans (one_le_mul_of_one_le_of_one_le h.Y_range.1.le
      (by linarith only [v.slope]))
  have hk₂ : (p.yl*p.dL/p.smt - 0.03)^2 ≤ (Y L*p.dL/sin T - 0.03)^2 := by
    have hsum : 0 ≤ Y L*p.dL/sin T + p.yl*p.dL/p.smt - 0.06 := by
      linarith only [hk₀, hk₁]
    linarith only [mul_nonneg (sub_nonneg.mpr hk) hsum]
  refine le_trans ?_ (v.endpoint.trans hk₂)
  have hsum := add_le_add (pow_le_pow_left₀ h.m_range.1.le hm.2 2)
    (pow_le_pow_left₀ (hyl.le.trans hy.1) hy.2 2)
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (add_le_add hsum le_rfl) (by norm_num)) (by norm_num))

end TetrationEnergy.Single.RangeProof

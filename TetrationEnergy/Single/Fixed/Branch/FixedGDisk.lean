import TetrationEnergy.Single.Fixed.Branch.FixedGReciprocal

/-! Disk estimates for the reciprocal derivative. The parabolic constraint
on U is essential near the outer edge of the larger strip. -/

set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Fixed.Gluing
open Complex

private theorem quadratic_lt {a b x p q r : ℝ} (h : Box x a b) (hp : 0 ≤ p)
    (ha : p*a^2 + q*a < r) (hb : p*b^2 + q*b < r) : p*x^2 + q*x < r := by
  rcases le_total 0 (p*(x+a)+q) with hh|hh
  · have hh' : 0 ≤ p*(x+b)+q := by
      linarith only [hh,mul_le_mul_of_nonneg_left (h.lo.trans h.hi) hp]
    linarith only [hb,mul_nonneg (sub_nonneg.mpr h.hi) hh']
  · linarith only [ha,mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr h.lo) hh]

theorem sub_one_sq (z : ℂ) : ‖z-1‖^2 = ‖z‖^2 + 1 - 2*z.re := by
  rw [← normSq_eq_norm_sq,normSq_sub,normSq_eq_norm_sq,normSq_one,map_one,mul_one]

variable {D u : ℂ} {b : ℝ}

private theorem linear_real (hb : Box b 0.096 0.185) (hr : ‖u‖ ≤ 8.6)
    (hu : 0.2*‖u‖^2 - 0.77*‖u‖ ≤ u.re) :
    0.56 + (0.01 + 0.016*‖u‖^2) < (1 + (b : ℂ)*u).re := by
  have hh : 0*b^2 + (-u.re)*b < 1 - (0.56 + (0.01 + 0.016*‖u‖^2)) := by
    apply quadratic_lt hb le_rfl
    · linarith only [hr,hu,sq_nonneg (‖u‖-8.6)]
    · linarith only [norm_nonneg u,hu,sq_nonneg (‖u‖-3.5)]
  rw [add_re,one_re,mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero]
  linarith only [hh]

private theorem linear_disk (hb : Box b 0.096 0.185) (hr : ‖u‖ ≤ 8.6)
    (hu : 0.2*‖u‖^2 - 0.77*‖u‖ ≤ u.re) :
    ‖1 + (b : ℂ)*u - 2‖ < 1.99 - 0.016*‖u‖^2 := by
  have hp : 0 ≤ 1.99 - 0.016*‖u‖^2 := by
    linarith only [pow_le_pow_left₀ (norm_nonneg _) hr 2]
  have hh : ‖u‖^2*b^2 + (-2*u.re)*b < (1.99 - 0.016*‖u‖^2)^2 - 1 := by
    apply quadratic_lt hb (sq_nonneg _)
    · linarith only [hr,hu,sq_nonneg (‖u‖^2 - 68),sq_nonneg (‖u‖ - 8)]
    · linarith only [hr,hu,sq_nonneg (‖u‖^2 - 68),sq_nonneg (‖u‖ - 8)]
  apply lt_of_pow_lt_pow_left₀ 2 hp
  rw [show 1 + (b : ℂ)*u - 2 = b*u - 1 by ring,sub_one_sq,norm_mul,norm_real,
    Real.norm_eq_abs,abs_of_pos hb.positive,mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero]
  linarith only [hh]

theorem disk_wide (hb : Box b 0.096 0.185) (hr : ‖u‖ ≤ 8.6)
    (hu : 0.2*‖u‖^2 - 0.77*‖u‖ ≤ u.re)
    (he : ‖D - (1 + (b : ℂ)*u)‖ ≤ 0.01 + 0.016*‖u‖^2) :
    0.56 < D.re ∧ ‖D-2‖ < 2 := by
  constructor
  · have hh := (abs_le.mp ((abs_re_le_norm _).trans he)).1
    rw [sub_re] at hh
    linarith only [hh,linear_real hb hr hu]
  · have hh := (norm_sub_le_norm_sub_add_norm_sub D (1 + (b : ℂ)*u) 2).trans_lt
      (add_lt_add_of_le_of_lt he (linear_disk hb hr hu))
    linarith only [hh]

theorem disk_narrow (hb : Box b 0.096 0.185) (hr : ‖u‖ ≤ 1.64)
    (he : ‖D - (1 + (b : ℂ)*u)‖ ≤ 0.01 + 0.016*‖u‖^2) :
    ‖D-1‖ < 0.36 := by
  have hh := norm_sub_le_norm_sub_add_norm_sub D (1 + (b : ℂ)*u) 1
  rw [add_sub_cancel_left,norm_mul,norm_real,Real.norm_eq_abs,abs_of_pos hb.positive] at hh
  linarith only [he,hh,mul_le_mul hb.hi hr (norm_nonneg _) (by norm_num),
    pow_le_pow_left₀ (norm_nonneg _) hr 2]

end TetrationEnergy.Single.Fixed.Gluing

import TetrationEnergy.Single.Contour.ContourSymmetry

/-!
# Reciprocal exterior chart

Write u = exp(v − i b) in the lower half-plane. The horizontal ray to
the corner becomes a straight radius in u. The Möbius transformation
below takes it to the reciprocal exterior disk, with linear radial gap.
-/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Contour
open Set Metric Real
variable {T κ : ℝ} {u : ℂ} {γ : ℝ → ℂ} {U : ℂ → ℂ}

/-- The reciprocal of the exterior coordinate w. -/
def recip (T : ℝ) (u : ℂ) : ℂ := (1 - circleMap 0 1 T * u) / (circleMap 0 1 T - u)

theorem recip_den (hT : T ∈ Ioo 0 π) (hu : u.im ≤ 0) : circleMap 0 1 T - u ≠ 0 := by
  intro he
  rw [← sub_eq_zero.mp he, circleMap_zero_im, one_mul] at hu
  exact (sin_pos_of_pos_of_lt_pi hT.1 hT.2).not_ge hu

theorem recip_gap (hT : T ∈ Ioo 0 π) (hu : u.im ≤ 0) :
    (1 - ‖recip T u‖^2) * ‖circleMap 0 1 T - u‖^2 = -4 * sin T * u.im := by
  have hn := norm_ne_zero_iff.mpr (recip_den hT hu)
  rw [recip, norm_div, div_pow, sub_mul, div_mul_cancel₀ _ (pow_ne_zero 2 hn), one_mul,
    ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
    Complex.normSq_sub, Complex.normSq_sub, Complex.normSq_one, Complex.normSq_mul]
  have ha : Complex.normSq (circleMap 0 1 T) = 1 := by
    rw [Complex.normSq_eq_norm_sq]
    simp
  rw [ha, one_mul, one_mul, Complex.conj_re, Complex.mul_re, Complex.mul_re,
    Complex.conj_re, Complex.conj_im, circleMap_zero_im]
  ring

theorem recip_lt_one (hT : T ∈ Ioo 0 π) (hu : u.im < 0) : ‖recip T u‖ < 1 := by
  have h : 0 < (1 - ‖recip T u‖^2) * ‖circleMap 0 1 T - u‖^2 := by
    rw [recip_gap hT hu.le]
    exact mul_pos_of_neg_of_neg (mul_neg_of_neg_of_pos (by norm_num)
      (sin_pos_of_pos_of_lt_pi hT.1 hT.2)) hu
  nlinarith [pos_of_mul_pos_left h (sq_nonneg _)]

theorem recip_radius (hT : T ∈ Ioo 0 π) (hu : u.im < 0) (hu' : ‖u‖ ≤ 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ r ∈ Ioo (0:ℝ) 1, ‖recip T (r*u)‖ ≤ 1-c*r := by
  refine ⟨sin T * (-u.im) / 2,half_pos (mul_pos (sin_pos_of_pos_of_lt_pi hT.1 hT.2)
    (neg_pos.mpr hu)),?_⟩
  intro r hr
  have hn : ((r:ℂ)*u).im < 0 := by
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
    exact mul_neg_of_pos_of_neg hr.1 hu
  have h := recip_lt_one hT hn
  have he := recip_gap hT hn.le
  rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero] at he
  have hd : ‖circleMap 0 1 T - r*u‖ ≤ 2 := by
    apply (norm_sub_le _ _).trans
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hr.1.le,
      show ‖circleMap 0 1 T‖ = 1 by simp]
    nlinarith [mul_le_of_le_one_right hr.1.le hu',hr.2]
  have hb : (1 + ‖recip T (r*u)‖) * ‖circleMap 0 1 T - r*u‖^2 ≤ 2*2^2 :=
    mul_le_mul (by linarith) (pow_le_pow_left₀ (norm_nonneg _) hd _) (sq_nonneg _) (by norm_num)
  linarith only [he, mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr h.le)]

theorem recip_zero (T : ℝ) : recip T 0 = circleMap 0 1 (-T) := by
  rw [recip, mul_zero, sub_zero, sub_zero, div_eq_iff (norm_ne_zero_iff.mp (by simp)),
    mul_comm,circle_mul_neg]

theorem recip_pole (T : ℝ) : recip T (circleMap 0 1 (-T)) = 0 := by
  rw [recip, circle_mul_neg,sub_self,zero_div]

theorem recip_nonzero (hT : T ∈ Ioo 0 π) (hu : u.im < 0) (hu' : ‖u‖ < 1) :
    recip T u ≠ 0 := by
  refine div_ne_zero (sub_ne_zero.mpr ?_) (recip_den hT hu.le)
  intro he
  have hh := congrArg norm he
  simp only [norm_one,norm_mul, norm_circleMap_zero,abs_one,one_mul] at hh
  exact hu'.ne hh.symm

theorem recip_simple (hT : T ∈ Ioo 0 π) (hz : γ 0 = circleMap 0 1 (-T))
    (hs : deriv γ 0 ≠ 0) : deriv (fun r => recip T (γ r)) 0 ≠ 0 := by
  have hd : circleMap 0 1 T - γ 0 ≠ 0 := recip_den hT (by
    rw [hz,circleMap_zero_im,one_mul,sin_neg]
    exact neg_nonpos.mpr (sin_pos_of_pos_of_lt_pi hT.1 hT.2).le)
  have ha : circleMap 0 1 T ≠ 0 := norm_ne_zero_iff.mp (by simp)
  have h := (differentiableAt_of_deriv_ne_zero hs).hasDerivAt
  have he := ((hasDerivAt_const (0:ℝ) (1:ℂ)).sub (h.const_mul (circleMap 0 1 T))).fun_div
    ((hasDerivAt_const (0:ℝ) (circleMap 0 1 T)).sub h) hd
  unfold recip
  simp only [Pi.sub_apply] at he
  rw [he.deriv]
  simp only [hz,circle_mul_neg,sub_self,zero_mul,sub_zero,zero_sub]
  rw [hz] at hd
  exact div_ne_zero (mul_ne_zero (neg_ne_zero.mpr (mul_ne_zero ha hs)) hd) (pow_ne_zero _ hd)

theorem smooth_of_contDiffAt (h : ∀ r ∈ Icc (0:ℝ) 1, ContDiffAt ℝ 1 γ r) :
    ∃ D, SmoothPiece γ D := by
  have hd : ContinuousOn (deriv γ) (Icc 0 1) := fun r hr =>
    ((h r hr).derivWithin (m := 0) (by simp)).continuousAt.continuousWithinAt
  obtain ⟨D,hD⟩ := isCompact_Icc.exists_bound_of_continuousOn hd
  refine ⟨D,(norm_nonneg _).trans (hD 0 (left_mem_Icc.mpr zero_le_one)),
    fun r hr => (h r hr).continuousAt.continuousWithinAt,
    fun r hr => (h r (Ioo_subset_Icc_self hr)).differentiableAt one_ne_zero,
    hd.mono Ioo_subset_Icc_self,fun r hr => hD r (Ioo_subset_Icc_self hr)⟩

theorem recip_smooth (hT : T ∈ Ioo 0 π) (h : ∀ r ∈ Icc (0:ℝ) 1, ContDiffAt ℝ 1 γ r)
    (hi : ∀ r ∈ Icc (0:ℝ) 1, (γ r).im ≤ 0) :
    ∃ D, SmoothPiece (fun r => recip T (γ r)) D := by
  apply smooth_of_contDiffAt
  intro r hr
  unfold recip
  simp only [div_eq_mul_inv]
  have hd := recip_den hT (hi r hr)
  have hg := h r hr
  fun_prop (disch := assumption)

/-- Data for one side of the path in the u-coordinate. -/
structure LowerPath (κ T : ℝ) (U : ℂ → ℂ) where
  curve : ℝ → ℂ
  origin : curve 0 = circleMap 0 1 (-T)
  smooth : ∀ r ∈ Icc (0:ℝ) 1, ContDiffAt ℝ 1 curve r
  simple : deriv curve 0 ≠ 0
  lower : ∀ r ∈ Icc (0:ℝ) 1, (curve r).im < 0
  small : ∀ r ∈ Ioc (0:ℝ) 1, ‖curve r‖ < 1
  edge_gap : ∃ δ : ℝ, 0 < δ ∧ ∀ r ∈ Ioo (0:ℝ) 1,
    farthest U (recip T (r * curve 1)) ≤ κ - δ
  pole_gap : ∃ c : ℝ, 0 < c ∧ ∀ r ∈ Ioo (0:ℝ) 1,
    (farthest U (recip T (curve r)))^2 + c*‖recip T (curve r)‖^2 ≤ κ^2

def LowerPath.half (p : LowerPath κ T U) (hT : T ∈ Ioo 0 π) :
    HalfPath κ U (circleMap 0 1 (-T)) where
  edge := fun r => recip T (r * p.curve 1)
  pole := fun r => recip T (p.curve r)
  start := by simp [recip_zero]
  join := by simp
  zero := by rw [p.origin,recip_pole]
  simple := recip_simple hT p.origin p.simple
  nonzero := fun r hr => recip_nonzero hT (p.lower r (Ioc_subset_Icc_self hr)) (p.small r hr)
  edge_smooth := by
    apply recip_smooth (γ := fun r => r * p.curve 1) hT (fun _ _ =>
      Complex.ofRealCLM.contDiff.contDiffAt.mul (contDiffAt_const (c := p.curve 1)))
    intro r hr
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
    exact mul_nonpos_of_nonneg_of_nonpos hr.1
      (p.lower 1 (right_mem_Icc.mpr zero_le_one)).le
  pole_smooth := recip_smooth hT p.smooth (fun r hr => (p.lower r hr).le)
  edge_radius := recip_radius hT (p.lower 1 (right_mem_Icc.mpr zero_le_one))
    (p.small 1 (right_mem_Ioc.mpr zero_lt_one)).le
  edge_gap := p.edge_gap
  pole_radius := fun r hr => recip_lt_one hT (p.lower r hr)
  pole_gap := p.pole_gap

end TetrationEnergy.Single.Contour

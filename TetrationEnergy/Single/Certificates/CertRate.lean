import TetrationEnergy.Single.Certificates.CertSeam

/-! Exponential decay of the third derivative of the residual. The
Riccati equation for the arcs avoids differentiating quotients repeatedly. -/

set_option autoImplicit false
namespace TetrationEnergy.Single.Fixed.Cert
open Real
open Complex (I)

noncomputable section

variable {q : ℂ} {L : ℝ}

def arcLine (q : ℂ) (L x : ℝ) := arcPoint q (scale L*x)

def arcD (q : ℂ) (L x : ℝ) := (scale L:ℂ)/2 * (1-arcLine q L x^2)

private theorem riccati (hq : q = I ∨ q = -I) (x : ℝ) :
    -q*arcPoint q x/(cosh x:ℂ) = (1-arcPoint q x^2)/2 := by
  have hc := Complex.ofReal_ne_zero.mpr (cosh_pos x).ne'
  have hs : (cosh x : ℂ)^2 - (sinh x : ℂ)^2 = 1 := by
    exact_mod_cast cosh_sq_sub_sinh_sq x
  have hq₂ : q^2 = -1 := by rcases hq with rfl|rfl <;> simp
  unfold arcPoint
  field_simp
  linear_combination -hs - hq₂

private theorem arc_first (hq : q = I ∨ q = -I) (L x : ℝ) :
    HasDerivAt (arcLine q L) (arcD q L x) x := by
  have h := (arcPoint_deriv hq (scale L*x)).scomp x
    ((hasDerivAt_id' x).const_mul (scale L))
  refine h.congr_deriv ?_
  rw [Complex.real_smul,riccati hq,arcD,arcLine]
  push_cast
  ring

private theorem arc_second (hq : q = I ∨ q = -I) (L x : ℝ) :
    HasDerivAt (arcD q L) (-(scale L:ℂ)*arcLine q L x*arcD q L x) x := by
  have h := (((arc_first hq L x).pow 2).const_sub 1).const_mul ((scale L:ℂ)/2)
  refine h.congr_deriv ?_
  ring

def arcThird (hq : q = I ∨ q = -I) (L : ℝ) : Third (arcLine q L) where
  d := arcD q L
  e x := -(scale L:ℂ)*arcLine q L x*arcD q L x
  t x := -(scale L:ℂ)*(arcD q L x^2 - (scale L:ℂ)*arcLine q L x^2*arcD q L x)
  first := arc_first hq L
  second := arc_second hq L
  third x := by
    refine (((arc_first hq L x).const_mul (-(scale L:ℂ))).fun_mul
      (arc_second hq L x)).congr_deriv ?_
    ring

private theorem arc_speed (hq : q = I ∨ q = -I) (h : Certificate L)
    {x y : ℝ} (hx : 0 ≤ x) (hy : x-0.32 ≤ y) :
    ‖arcD q L y‖ ≤ 0.64*weight x := by
  have ha : 0.60 < scale L := h.strip.1
  have hb : scale L < 0.64 := h.strip.2.1
  have hp : 0 < scale L := lt_trans (by norm_num) ha
  have he := (arcPoint_deriv hq (scale L*y)).differentiableAt.hasDerivAt.scomp y
    ((hasDerivAt_id' y).const_mul (scale L))
  rw [(arc_first hq L y).unique he,norm_smul,Real.norm_eq_abs,mul_one,abs_of_pos hp]
  apply mul_le_mul hb.le _ (norm_nonneg _) (by norm_num)
  apply le_min
  · have hn : ‖q‖ = 1 := by rcases hq with rfl|rfl <;> simp
    rw [(arcPoint_deriv hq (scale L*y)).deriv,norm_div,norm_mul,norm_neg,hn,
      arcPoint_unit hq,one_mul,Complex.norm_real,Real.norm_of_nonneg (cosh_pos _).le]
    exact div_le_one_of_le₀ (one_le_cosh _) (cosh_pos _).le
  · apply (arcPoint_deriv_bound hq _).trans
    have hh : -(scale L*y) ≤ log 2 + -0.60*x := by
      linarith only [mul_le_mul_of_nonneg_left hy hp.le,mul_le_mul_of_nonneg_right ha.le hx,
        hb,Box.logTwo.lo]
    have ht := exp_le_exp.mpr hh
    rw [exp_add,exp_log (by norm_num : (0:ℝ) < 2)] at ht
    linarith only [ht]

private theorem arc_bound (hq : q = I ∨ q = -I) (h : Certificate L)
    {x y : ℝ} (hx : 0 ≤ x) (hy : x-0.32 ≤ y) :
    (arcThird hq L).Bound y (0.64*weight x) (0.41*weight x) (0.53*weight x) := by
  have ha : ‖(scale L : ℂ)‖ ≤ 0.64 := by
    rw [Complex.norm_real,Real.norm_eq_abs,scale,abs_of_pos (lt_trans (by norm_num) h.strip.1)]
    exact h.strip.2.1.le
  have hz : ‖arcLine q L y‖ = 1 := arcPoint_unit hq _
  have hv := arc_speed hq h hx hy
  have hw := (weight_pos x).le
  have hu : ‖arcD q L y‖ ≤ 0.64 := hv.trans (mul_le_of_le_one_right (by norm_num) (weight_le x))
  constructor
  · exact hv
  · change ‖-(scale L:ℂ)*arcLine q L y*arcD q L y‖ ≤ _
    rw [norm_mul,norm_mul,norm_neg,hz,mul_one]
    exact (mul_le_mul ha hv (norm_nonneg _) (by norm_num)).trans (by linarith only [hw])
  · change ‖-(scale L:ℂ)*(arcD q L y^2 - (scale L:ℂ)*arcLine q L y^2*arcD q L y)‖ ≤ _
    rw [norm_mul,norm_neg]
    refine (mul_le_mul ha (norm_sub_le _ _) (norm_nonneg _) (by norm_num)).trans ?_
    simp only [norm_mul,norm_pow,hz,one_pow,mul_one]
    rw [pow_two]
    have he := mul_le_mul hu hv (norm_nonneg _) (by norm_num)
    have hf := mul_le_mul ha hv (norm_nonneg _) (by norm_num)
    linarith only [he,hf,hw]

def edgeThird (hq : q = I ∨ q = -I) (L : ℝ) (l : Pairs) :
    Third (fun y => B L l (arcLine q L y)) :=
  (bThird L l).outer (arcThird hq L)

variable {r A : ℝ} {l : Pairs}

private theorem edge_bound (hq : q = I ∨ q = -I) (h : Fit L l r A) (hm : Moments l)
    {x y : ℝ} (hx : 0 ≤ x) (hy : x-0.32 ≤ y) :
    (edgeThird hq L l).Bound y (0.103*weight x) (0.30*weight x) (2.55*weight x) := by
  have hz : ‖arcLine q L y‖ = 1 := arcPoint_unit hq _
  have ht := (bThird_bound h hm hz).outer (arc_bound hq h.certificate hx hy)
  have hw := (weight_pos x).le
  have hu : weight x^2 ≤ weight x := by
    rw [pow_two]
    exact mul_le_of_le_one_right hw (weight_le x)
  have hv : weight x^3 ≤ weight x := by
    rw [pow_succ]
    exact (mul_le_of_le_one_right (sq_nonneg _) (weight_le x)).trans hu
  exact ⟨ht.first.trans (by linarith only [hw]),ht.second.trans (by linarith only [hw,hu]),
    ht.third.trans (by linarith only [hw,hu,hv])⟩

def residualThird (h : Certificate L) (l : Pairs) : Third (E L l) :=
  (edgeThird (Or.inl rfl : I = I ∨ I = -I) L l).jump
    ((edgeThird (Or.inr rfl : -I = I ∨ -I = -I) L l).inner (seamThird h)) (jumpThird h)

theorem residual_rate (h : Fit L l r A) (hm : Moments l) {x : ℝ} (hx : 0 ≤ x) :
    ‖(residualThird h.certificate l).t x‖ ≤ 6.25*weight x := by
  have ha := (edge_bound (Or.inl rfl : I = I ∨ I = -I) h hm hx
    (show x-0.32 ≤ x by linarith)).third
  have hg : x-0.32 ≤ g L x := by
    linarith only [(h.certificate.seam_tail x).1,h.certificate.ell.2]
  have hb := ((edge_bound (Or.inr rfl : -I = I ∨ -I = -I) h hm hx hg).inner
    (seam_bound h.certificate x)).third
  have hc := jump_rate h.certificate hx
  have hw := weight_pos x
  unfold residualThird
  simp only [Third.jump]
  apply (norm_add_le _ _).trans
  rw [Complex.norm_real]
  exact (add_le_add ((norm_sub_le _ _).trans (add_le_add ha hb)) hc).trans
    (by linarith only [hw])

end

end TetrationEnergy.Single.Fixed.Cert


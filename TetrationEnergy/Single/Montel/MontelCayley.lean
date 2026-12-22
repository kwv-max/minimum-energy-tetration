import TetrationEnergy.Single.Montel.MontelJoin

/-!
# The branch jump at a corner

The Cayley coordinate (a-z)/(a+z) maps the disk to the right half-plane.
At the circle the two coordinates are opposite nonzero imaginary numbers.
Their powers of exponent 1-β have a constant ratio on each side of a.
-/
noncomputable section
namespace TetrationEnergy.Single.Corner
open Set Filter Topology Metric Real
open scoped ComplexConjugate
variable {a z β : ℂ}

def cay (a z : ℂ) : ℂ := (a-z)/(a+z)

theorem cay_analytic (h : a+z ≠ 0) : AnalyticAt ℂ (cay a) z :=
  (analyticAt_const.sub analyticAt_id).div (analyticAt_const.add analyticAt_id) h

theorem cay_zero (a : ℂ) : cay a a = 0 := by simp [cay]

theorem cay_deriv (ha : a ≠ 0) : deriv (cay a) a ≠ 0 := by
  have hs : a+a ≠ 0 := by rw [← two_mul]; exact mul_ne_zero two_ne_zero ha
  have hd := (((hasDerivAt_const a a).sub (hasDerivAt_id' a)).div
    ((hasDerivAt_const a a).add (hasDerivAt_id' a)) hs).deriv
  change deriv (((fun _ : ℂ => a) - (fun q => q)) / ((fun _ : ℂ => a) + (fun q => q))) a ≠ 0
  rw [hd]
  simp [ha]

theorem cay_re (ha : ‖a‖ = 1) (z : ℂ) :
    (cay a z).re = (1-‖z‖^2)/‖a+z‖^2 := by
  rw [cay, Complex.div_re, ← add_div, Complex.normSq_eq_norm_sq, Complex.sub_re, Complex.add_re,
    Complex.sub_im, Complex.add_im]
  congr 1
  have h : a.re*a.re + a.im*a.im = 1 := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, ha, one_pow]
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  linear_combination h

theorem cay_in (ha : ‖a‖ = 1) (hz : ‖z‖ ≤ 1) (hne : z ≠ a) (hn : a+z ≠ 0) :
    cay a z ∈ Complex.slitPlane := by
  by_cases h : (cay a z).im = 0
  · left
    have hr : 0 ≤ (cay a z).re := by
      rw [cay_re ha]
      exact div_nonneg (by nlinarith [norm_nonneg z]) (sq_nonneg _)
    exact lt_of_le_of_ne hr (fun e => div_ne_zero (sub_ne_zero.mpr hne.symm) hn
      (Complex.ext (e.symm.trans Complex.zero_re.symm) (h.trans Complex.zero_im.symm)))
  · exact Or.inr h

theorem cay_out (ha : ‖a‖ = 1) (hz : 1 ≤ ‖z‖) (hne : z ≠ a) (hn : a+z ≠ 0) :
    -cay a z ∈ Complex.slitPlane := by
  by_cases h : (-cay a z).im = 0
  · left
    have hr : 0 ≤ (-cay a z).re := by
      rw [Complex.neg_re, cay_re ha, ← neg_div, neg_sub]
      exact div_nonneg (by nlinarith) (sq_nonneg _)
    exact lt_of_le_of_ne hr (fun e => neg_ne_zero.mpr (div_ne_zero (sub_ne_zero.mpr hne.symm) hn)
      (Complex.ext (e.symm.trans Complex.zero_re.symm) (h.trans Complex.zero_im.symm)))
  · exact Or.inr h

private theorem cpow_opposite_pos (hr : z.re = 0) (hi : 0 < z.im) (γ : ℂ) :
    z ^ γ = Complex.exp (π * Complex.I * γ) * (-z) ^ γ := by
  have hn : z ≠ 0 := fun he => hi.ne (by rw [he, Complex.zero_im])
  have hlog : Complex.log z = π * Complex.I + Complex.log (-z) := by
    apply Complex.ext
    · simp [Complex.log_re]
    · have h1 := Complex.arg_eq_pi_div_two_iff.mpr ⟨hr, hi⟩
      have h2 := Complex.arg_eq_neg_pi_div_two_iff.mpr
        (show (-z).re = 0 ∧ (-z).im < 0 by simp [hr, hi])
      simp [Complex.log_im, h1, h2]
      ring
  rw [Complex.cpow_def_of_ne_zero hn, Complex.cpow_def_of_ne_zero (neg_ne_zero.mpr hn),
    hlog, add_mul, Complex.exp_add]

private theorem cpow_opposite_neg (hr : z.re = 0) (hi : z.im < 0) (γ : ℂ) :
    z ^ γ = Complex.exp (-(π * Complex.I * γ)) * (-z) ^ γ := by
  have h := cpow_opposite_pos (z := -z) (by simp [hr]) (by simp [hi]) γ
  rw [neg_neg] at h
  rw [h, ← mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_mul]

/-- The choice of sign distinguishes the upper and lower corners. -/
def phase (a β : ℂ) : ℂ :=
  if 0 < a.im then -(π * Complex.I * (1-β)) else π * Complex.I * (1-β)

def multiplier (a β : ℂ) : ℂ := Complex.exp (-(2 * phase a β))

theorem jump (ha : ‖a‖ = 1) (hi : a.im ≠ 0) (β : ℂ) :
    ∀ᶠ z in 𝓝[≠] a, ‖z‖ = 1 → cay a z ^ (1-β) =
      Complex.exp (phase a β) * (if z.re < a.re then 1 else multiplier a β) *
        (-cay a z) ^ (1-β) := by
  have ht : ContinuousAt (fun z => (a+z).im) a :=
    Complex.continuous_im.continuousAt.comp (continuousAt_const.add continuousAt_id)
  have hs : ∀ᶠ z in 𝓝 a, (0 < a.im ∧ 0 < (a+z).im) ∨ (a.im < 0 ∧ (a+z).im < 0) := by
    rcases hi.lt_or_gt with h | h
    · exact (ht.eventually (gt_mem_nhds (by simp; linarith : (a+a).im < 0))).mono fun _ hz =>
        Or.inr ⟨h, hz⟩
    · exact (ht.eventually (lt_mem_nhds (by simp; linarith : 0 < (a+a).im))).mono fun _ hz =>
        Or.inl ⟨h, hz⟩
  have hmul : Complex.exp (phase a β) * multiplier a β = Complex.exp (-(phase a β)) := by
    rw [multiplier, ← Complex.exp_add]
    congr 1
    ring
  filter_upwards [self_mem_nhdsWithin, hs.filter_mono nhdsWithin_le_nhds] with z hne hsgn hz
  have hn : a+z ≠ 0 := by
    intro h
    rw [h, Complex.zero_im] at hsgn
    simp at hsgn
  have hr : (cay a z).re = 0 := by rw [cay_re ha, hz]; simp
  have him : (cay a z).im ≠ 0 := by
    intro h
    exact Complex.slitPlane_ne_zero (cay_in ha hz.le hne hn) (Complex.ext hr h)
  have he : z.re - a.re = (cay a z).im * (a+z).im := by
    have h := congrArg Complex.re (show cay a z * (a+z) = a-z from div_mul_cancel₀ _ hn)
    rw [Complex.mul_re, hr, Complex.sub_re] at h
    linarith
  rcases hsgn with ⟨h, h'⟩ | ⟨h, h'⟩
  · rcases him.lt_or_gt with hi' | hi'
    · have hl := sub_neg.mp (he.trans_lt (mul_neg_of_neg_of_pos hi' h'))
      rw [if_pos hl, mul_one, phase, if_pos h]
      exact cpow_opposite_neg hr hi' _
    · have hl := sub_pos.mp (he.symm ▸ mul_pos hi' h' : 0 < z.re - a.re)
      rw [if_neg hl.not_gt, hmul, phase, if_pos h, neg_neg]
      exact cpow_opposite_pos hr hi' _
  · rcases him.lt_or_gt with hi' | hi'
    · have hl := sub_pos.mp (he.symm ▸ mul_pos_of_neg_of_neg hi' h' : 0 < z.re - a.re)
      rw [if_neg hl.not_gt, hmul, phase, if_neg h.not_gt]
      exact cpow_opposite_neg hr hi' _
    · have hl := sub_neg.mp (he.trans_lt (mul_neg_of_pos_of_neg hi' h'))
      rw [if_pos hl, mul_one, phase, if_neg h.not_gt]
      exact cpow_opposite_pos hr hi' _

theorem cay_analytic_center (ha : a ≠ 0) : AnalyticAt ℂ (cay a) a :=
  cay_analytic (by rw [← two_mul]; exact mul_ne_zero two_ne_zero ha)

def outerCay (a q : ℂ) : ℂ := -cay a q⁻¹

theorem outerCay_analytic (ha : a ≠ 0) : AnalyticAt ℂ (outerCay a) a⁻¹ := by
  have hh : AnalyticAt ℂ (cay a) (a⁻¹)⁻¹ := by rw [inv_inv]; exact cay_analytic_center ha
  exact (hh.comp (analyticAt_id.inv (inv_ne_zero ha))).neg

theorem outerCay_deriv (ha : a ≠ 0) : deriv (outerCay a) a⁻¹ ≠ 0 := by
  have hh : AnalyticAt ℂ (cay a) (a⁻¹)⁻¹ := by rw [inv_inv]; exact cay_analytic_center ha
  have hd := (hh.differentiableAt.hasDerivAt.comp a⁻¹ (hasDerivAt_inv (inv_ne_zero ha))).neg
  have h : HasDerivAt (outerCay a) _ a⁻¹ := hd
  rw [h.deriv, inv_inv]
  exact neg_ne_zero.mpr (mul_ne_zero (cay_deriv ha)
    (neg_ne_zero.mpr (inv_ne_zero (pow_ne_zero _ (inv_ne_zero ha)))))

end TetrationEnergy.Single.Corner

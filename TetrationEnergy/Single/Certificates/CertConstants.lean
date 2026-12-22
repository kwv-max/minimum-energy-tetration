import TetrationEnergy.Single.Certificates.CertElementary

/-! Enclosures for all constants used at mesh points. The angle of β is
bracketed by comparing tangents, so its branch is fixed analytically. -/

set_option autoImplicit false
namespace TetrationEnergy.Single.Fixed.Cert
open Real
open Complex (I)

open Set

structure Params where
  theta : RBox
  ell : RBox
  alpha : RBox
  linear : RBox

structure Params.Valid (p : Params) (L : ℝ) (l : Pairs) : Prop where
  theta : p.theta.Holds (θ L)
  ell : p.ell.Holds (ℓ L)
  alpha : p.alpha.Holds (scale L)
  linear : p.linear.Holds (C₁ L l)

def paramsTwo : Params :=
  ⟨⟨108646115750000,150000⟩,⟨20511068860000,240000⟩,
   ⟨60453327200000,100000⟩,⟨4815445000000,7000000⟩⟩

def paramsE : Params :=
  ⟨⟨133723570150000,150000⟩,⟨31813150525000,165000⟩,
   ⟨63518493000000,100000⟩,⟨7682269000000,7000000⟩⟩

private theorem from_box {x a b : ℝ} {u : RBox} (h : Box x a b)
    (hl : (u.mid:ℝ)-u.rad ≤ a*N) (hh : b*N ≤ (u.mid:ℝ)+u.rad) : u.Holds x := by
  rw [RBox.Holds,abs_le]
  constructor
  · linarith only [hl,mul_le_mul_of_nonneg_right h.lo Npos'.le]
  · linarith only [hh,mul_le_mul_of_nonneg_right h.hi Npos'.le]

private def compareAngle (r i t : RBox) : RBox :=
  ((t.mul t.sincS).mul r).sub (t.cosS.mul i)

private theorem compare_ok {r i t : RBox} {z : ℂ} {x : ℝ}
    (hr : r.Holds z.re) (hi : i.Holds z.im) (ht : t.Holds x)
    (hl : 0 < x) (hh : x ≤ 1.34) :
    (compareAngle r i t).Holds (sin x*z.re-cos x*z.im) := by
  have hu := ((ht.mul (ht.sincS hl hh)).mul hr).sub ((ht.cosS hl hh).mul hi)
  rw [sinc_of_ne_zero hl.ne',mul_div_cancel₀ _ hl.ne'] at hu
  exact hu

private theorem angle_bounds {r i s t : RBox} {z : ℂ} {x y : ℝ}
    (hr : r.Holds z.re) (hi : i.Holds z.im) (hp : 0 < z.re) (hq : 0 < z.im)
    (hs : s.Holds x) (ht : t.Holds y)
    (hx : 0 < x) (hx' : x ≤ 1.34) (hy : 0 < y) (hy' : y ≤ 1.34)
    (hl : (compareAngle r i s).mid + (compareAngle r i s).rad ≤ 0)
    (hh : (compareAngle r i t).rad ≤ (compareAngle r i t).mid) :
    x ≤ z.arg ∧ z.arg ≤ y := by
  have hm : z.arg ∈ Ioo (-(π/2)) (π/2) :=
    ⟨(neg_lt_zero.mpr pi_div_two_pos).trans_le (Complex.arg_nonneg_iff.mpr hq.le),
      Complex.arg_lt_pi_div_two_iff.mpr (Or.inl hp)⟩
  have hxm : x ∈ Ioo (-(π/2)) (π/2) := ⟨by linarith [pi_pos],by linarith [pi_gt_three]⟩
  have hym : y ∈ Ioo (-(π/2)) (π/2) := ⟨by linarith [pi_pos],by linarith [pi_gt_three]⟩
  rw [← strictMonoOn_tan.le_iff_le hxm hm,← strictMonoOn_tan.le_iff_le hm hym,
    Complex.tan_arg,tan_eq_sin_div_cos,tan_eq_sin_div_cos,
    div_le_div_iff₀ (cos_pos_of_mem_Ioo hxm) hp,div_le_div_iff₀ hp (cos_pos_of_mem_Ioo hym)]
  constructor
  · have he := (abs_le.mp (compare_ok hr hi hs hx hx')).2
    have hh' : ((compareAngle r i s).mid:ℝ)+(compareAngle r i s).rad ≤ 0 := by exact_mod_cast hl
    apply le_of_mul_le_mul_right _ Npos'
    linarith only [he,hh']
  · have he := (abs_le.mp (compare_ok hr hi ht hy hy')).1
    have hh' : ((compareAngle r i t).rad:ℝ) ≤ (compareAngle r i t).mid := by exact_mod_cast hh
    apply le_of_mul_le_mul_right _ Npos'
    linarith only [he,hh']

private theorem two_angle : 0.03944870 ≤ (β (log 2)).arg ∧ (β (log 2)).arg ≤ 0.03944880 := by
  have hr : RBox.Holds ⟨82708433500000,500000⟩ (β (log 2)).re := by
    apply from_box two_beta_re <;> norm_num [N]
  have hi : RBox.Holds ⟨3264438000000,1000000⟩ (β (log 2)).im := by
    apply from_box two_beta_im <;> norm_num [N]
  apply angle_bounds (s := ⟨3944870000000,0⟩) (t := ⟨3944880000000,0⟩)
    hr hi two_beta_re.positive two_beta_im.positive
  all_goals first | decide +kernel | norm_num [RBox.Holds,N]

private theorem e_angle : 0.06423309 ≤ (β 1).arg ∧ (β 1).arg ≤ 0.06423319 := by
  have hr : RBox.Holds ⟨78717232500000,500000⟩ (β 1).re := by
    apply from_box e_beta_re <;> norm_num [N]
  have hi : RBox.Holds ⟨5063220500000,500000⟩ (β 1).im := by
    apply from_box e_beta_im <;> norm_num [N]
  apply angle_bounds (s := ⟨6423309000000,0⟩) (t := ⟨6423319000000,0⟩)
    hr hi e_beta_re.positive e_beta_im.positive
  all_goals first | decide +kernel | norm_num [RBox.Holds,N]

theorem paramsTwo_ok : paramsTwo.Valid (log 2) dataTwo := by
  constructor
  · apply from_box two_bracket.theta <;> norm_num [paramsTwo,N]
  · apply from_box two_ell <;> norm_num [paramsTwo,N]
  · apply from_box (Box.pi.div ((Box.two.mul Box.pi).sub two_bracket.theta (by norm_num)))
    all_goals norm_num [paramsTwo,N]
  · rw [C₁,dataTwo_totals.2.2.1]
    norm_num [RBox.Holds,abs_le,paramsTwo,N]
    constructor <;> linarith only [two_angle.1,two_angle.2]

theorem paramsE_ok : paramsE.Valid 1 dataE := by
  constructor
  · apply from_box e_bracket.theta <;> norm_num [paramsE,N]
  · apply from_box e_ell <;> norm_num [paramsE,N]
  · apply from_box (Box.pi.div ((Box.two.mul Box.pi).sub e_bracket.theta (by norm_num)))
    all_goals norm_num [paramsE,N]
  · rw [C₁,dataE_totals.2.2.1]
    norm_num [RBox.Holds,abs_le,paramsE,N]
    constructor <;> linarith only [e_angle.1,e_angle.2]

end TetrationEnergy.Single.Fixed.Cert


import TetrationEnergy.Single.Welding.WeldBootstrap

/-! Real comparison of the argument kernel on a vertical line.
The half-linear correction makes this function increasing. -/
noncomputable section
namespace TetrationEnergy.Single.Weld
open Complex Set
open scoped Real

variable {z : ℂ} {x y r : ℝ}

def phase (z : ℂ) (y : ℝ) : ℝ := (K (z + (y:ℂ)*I)).im

theorem phase_deriv (hz : 0 < z.re) (y : ℝ) :
    HasDerivAt (phase z) ((exp (z + (y:ℂ)*I) - 1)⁻¹).re y := by
  have hc : HasDerivAt (fun w : ℂ => z + w*I) I (y:ℂ) := by
    simpa using (((hasDerivAt_id' (y:ℂ)).mul_const I).const_add z)
  have hd := ((K_deriv (z := z + (y:ℂ)*I) (by simpa using hz)).comp (y:ℂ) hc).comp_ofReal
  have hv := imCLM.hasFDerivAt.comp_hasDerivAt y hd
  convert! hv using 1
  simp [mul_im]

theorem phase_rate (hz : 0 < z.re) :
    (Real.exp z.re-1)/(Real.exp z.re+1) ≤ 1 + 2*((exp z - 1)⁻¹).re := by
  have he := Real.one_lt_exp_iff.mpr hz
  have hm : 0 < normSq (exp z - 1) := by
    rw [← Complex.sq_norm]
    have hn := norm_sub_norm_le (exp z) 1
    rw [norm_exp,norm_one] at hn
    exact pow_pos (by linarith only [hn,he]) _
  have hq : normSq (exp z - 1) ≤ (Real.exp z.re+1)^2 := by
    rw [← Complex.sq_norm]
    have hn := norm_sub_le (exp z) 1
    rw [norm_exp,norm_one] at hn
    gcongr
  have hh : normSq (exp z - 1) + 2 * (exp z - 1).re = (Real.exp z.re-1)*(Real.exp z.re+1) := by
    rw [normSq_sub,← Complex.sq_norm,norm_exp,normSq_one,map_one,mul_one,sub_re,one_re]
    ring
  rw [inv_re,← mul_div_assoc]
  conv_rhs => lhs; rw [← div_self hm.ne']
  rw [← add_div,hh]
  rw [div_le_div_iff₀ (by positivity) hm]
  convert! mul_le_mul_of_nonneg_left hq (sub_nonneg.mpr he.le) using 1
  ring

theorem phase_delta (hz : 0 < z.re) (hxy : x ≤ y)
    (hr : r ≤ (Real.exp z.re-1)/(Real.exp z.re+1)) :
    r*(y-x) ≤ (y-x) + 2*(phase z y - phase z x) := by
  have hd (s : ℝ) : HasDerivAt (fun v => v + 2 * phase z v - r * v)
      (1 + 2*((exp (z+(s:ℂ)*I)-1)⁻¹).re - r) s := by
    simpa only [mul_one] using! (((hasDerivAt_id' s).add ((phase_deriv hz s).const_mul 2)).sub
      ((hasDerivAt_id' s).const_mul r))
  have hm : Monotone (fun v => v + 2 * phase z v - r * v) := by
    refine monotone_of_deriv_nonneg (fun v => (hd v).differentiableAt) ?_
    intro v
    rw [(hd v).deriv]
    apply sub_nonneg.mpr
    exact le_trans hr (by
      simpa only [add_re,mul_re,I_re,mul_zero,ofReal_im,zero_mul,sub_zero,add_zero] using
        phase_rate (z := z+(v:ℂ)*I) (by simpa using hz))
  linarith only [hm hxy]

theorem rate_nonneg (hx : 0 ≤ x) :
    0 ≤ (Real.exp x-1)/(Real.exp x+1) :=
  div_nonneg (sub_nonneg.mpr (Real.one_le_exp_iff.mpr hx)) (by positivity)

theorem rate_mono (hxy : x ≤ y) :
    (Real.exp x-1)/(Real.exp x+1) ≤ (Real.exp y-1)/(Real.exp y+1) := by
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [Real.exp_le_exp.mpr hxy]

theorem phase_low (hz : 0 < z.re) (hp : 0 ≤ z.im) (hy : y ∈ Icc 0 π) :
    -z.im/2 ≤ phase z y := by
  have hd := phase_delta (z := (z.re:ℂ)) (x := y) (y := z.im+y)
    (by simpa using hz) (le_add_of_nonneg_left hp) (rate_nonneg hz.le)
  have hr : phase (z.re:ℂ) (z.im+y) = phase z y := by
    rw [phase,phase,ofReal_add,add_mul,← add_assoc,re_add_im]
  have hb : 0 ≤ phase (z.re:ℂ) y := by
    rw [phase,K,log_im,arg_nonneg_iff]
    simpa [exp_im] using mul_nonneg (Real.exp_pos (-z.re)).le
      (Real.sin_nonneg_of_nonneg_of_le_pi hy.1 hy.2)
  rw [hr] at hd
  linarith only [hd,hb]

theorem phase_tail (hz : 22 ≤ z.re) (y : ℝ) : phase z y ≤ 0.00000001 := by
  let w := exp (-(z+(y:ℂ)*I))
  have he : (100000001:ℝ) ≤ Real.exp z.re := by
    have hn : (100000001:ℝ) ≤ Real.exp 1 ^ 22 := by
      refine le_trans ?_ (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2.7)
        (by linarith only [Real.exp_one_gt_d9] : (2.7:ℝ) ≤ Real.exp 1) _)
      norm_num
    rw [← Real.exp_nat_mul] at hn
    push_cast at hn
    exact hn.trans (Real.exp_le_exp.mpr (by linarith only [hz]))
  have hw : ‖w‖ ≤ 1/100000001 := by
    simp only [w,norm_exp,neg_re,add_re,mul_re,I_re,mul_zero,ofReal_im,zero_mul,sub_zero,
      add_zero,Real.exp_neg,← one_div]
    exact one_div_le_one_div_of_le (by norm_num) he
  rw [phase,K,log_im]
  change (1-w).arg ≤ _
  have hr : 0 < (1-w).re := by
    rw [sub_re,one_re]
    linarith only [(re_le_norm w).trans hw]
  rcases le_total (1-w).arg 0 with hn|hn
  · linarith only [hn]
  refine (Real.le_tan hn (arg_lt_pi_div_two_iff.mpr (Or.inl hr))).trans ?_
  rw [tan_arg,div_le_iff₀ hr,sub_im,one_im,sub_re,one_re]
  linarith only [(abs_le.mp ((abs_im_le_norm w).trans hw)).1,(re_le_norm w).trans hw]

theorem phase_high (hz : 0 < z.re) (hp : 0 ≤ z.im) (ha : z.im ≤ 0.098*z.re)
    (hy : y ∈ Icc π (π+0.8)) : phase z y ≤ 0.00000001 := by
  rcases le_total 22 z.re with hr|hr
  · exact phase_tail hr y
  have hs : Real.sin (z.im+y) ≤ 0 := by
    rw [← sub_add_cancel (z.im+y) π,Real.sin_add_pi]
    exact neg_nonpos.mpr (Real.sin_nonneg_of_nonneg_of_le_pi
      (by linarith only [hy.1,hp]) (by linarith only [hr,ha,hy.2,Real.pi_gt_d4]))
  let w := 1 - exp (-(z+(y:ℂ)*I))
  have hrw : 0 < w.re := by
    have he : ‖exp (-(z+(y:ℂ)*I))‖ < 1 := by
      rw [norm_exp,Real.exp_lt_one_iff]
      simpa using hz
    exact sub_pos.mpr ((re_le_norm _).trans_lt he) |>.trans_eq (by simp [w])
  have hi : w.im ≤ 0 := by
    simp only [w,sub_im,one_im,zero_sub,exp_im,neg_re,neg_im,Real.sin_neg,mul_neg,neg_neg,
      add_re,add_im,mul_re,mul_im,I_re,I_im,ofReal_im,ofReal_re,mul_zero,mul_one,
      sub_zero,add_zero]
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos (-z.re)).le hs
  rw [phase,K,log_im]
  change w.arg ≤ _
  rcases le_total w.arg 0 with hn|hn
  · linarith only [hn]
  refine (Real.le_tan hn (arg_lt_pi_div_two_iff.mpr (Or.inl hrw))).trans ?_
  rw [tan_arg]
  exact le_trans (div_nonpos_of_nonpos_of_nonneg hi hrw.le) (by norm_num)

end TetrationEnergy.Single.Weld

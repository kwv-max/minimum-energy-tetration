import TetrationEnergy.Single.Fixed.Branch.FixedGCircle

/-! The two overlap inequalities of §5, uniformly for all real points
of [0,1]. The wedges here contain the ones from the stated numerical
bounds on the upper boundary of the basic coordinate. -/

set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Fixed
open Complex Gluing Set

namespace Gluing

private theorem tangent645 : Real.tan 0.645 < 0.753 := by
  have hh := trig_real (x := 0.645) (by norm_num) (by norm_num)
  rw [Real.tan_eq_sin_div_cos,div_lt_iff₀ (Real.cos_pos_of_mem_Ioo
    ⟨by linarith [Real.pi_pos],by linarith [Real.pi_gt_three]⟩)]
  linarith only [(abs_le.mp hh.1).1,(abs_le.mp hh.2).2]

private theorem tan_range {x r k : ℝ} (hx : -r ≤ x) (hu : x ≤ 0) (hr : r < Real.pi/2)
    (ht : Real.tan r ≤ k) : -k ≤ Real.tan x ∧ Real.tan x ≤ 0 := by
  have hi : -(Real.pi/2) < x := by linarith only [hx,hr]
  have hp : -x < Real.pi/2 := by linarith only [hi]
  have hh := Real.strictMonoOn_tan.monotoneOn
    (show -x ∈ Ioo (-(Real.pi/2)) (Real.pi/2) from
      ⟨by linarith [Real.pi_pos],hp⟩) ⟨by linarith [Real.pi_pos],hr⟩ (neg_le.mpr hx)
  rw [Real.tan_neg] at hh
  exact ⟨by linarith only [hh,ht],Real.tan_nonpos_of_nonpos_of_neg_pi_div_two_le hu hi.le⟩

private theorem distance {L p y k d : ℝ} {z : ℂ} (h : Certificate L) (hp : p ∈ Icc 0 1)
    (hz : |z.im| < Real.pi) (ht : -d ≤ Real.tan (z.im/2) ∧ Real.tan (z.im/2) ≤ 0)
    (hy : Y L ≤ y) (hd : 0 ≤ d) (hk : 1 < k) (he : 1+y^2 < k^2)
    (hl : -k < m L - 1 - y*d) : ‖J₀ L z - (p : ℂ)‖ < k := by
  have hn : |m L-p| ≤ 1 := abs_le.mpr
    ⟨by linarith only [h.m_range.1,hp.2],by linarith only [h.m_range.2,hp.1]⟩
  have hq := pow_le_pow_left₀ (abs_nonneg _) hn 2
  rw [sq_abs] at hq
  have hb : 0 < Y L := zero_lt_one.trans h.Y_range.1
  apply J₀_circle hz (zero_lt_one.trans hk)
  · linarith only [he,hq,pow_le_pow_left₀ hb.le hy 2]
  · rw [abs_lt]
    constructor
    · linarith only [hl,hp.2,mul_le_mul_of_nonneg_left ht.1 hb.le,
        mul_le_mul_of_nonneg_right hy hd]
    · linarith only [hk,(abs_le.mp hn).2,mul_nonpos_of_nonneg_of_nonpos hb.le ht.2]

end Gluing

theorem two_J₀_disk {z : ℂ} (hl : -1.55 ≤ z.im) (hu : z.im ≤ 0)
    {p : ℝ} (hp : p ∈ Icc 0 1) : ‖J₀ (Real.log 2) z - (p : ℂ)‖ < 1.93 := by
  have ht := tan_range (x := z.im/2) (r := Real.pi/4) (by linarith only [hl,Real.pi_gt_d2])
    (by linarith only [hu]) (by linarith [Real.pi_pos]) Real.tan_pi_div_four.le
  exact distance two hp (abs_lt.mpr
    ⟨by linarith only [hl,Real.pi_gt_three],by linarith only [hu,Real.pi_gt_three]⟩)
      ht two.Y_range.2.le (by norm_num) (by norm_num) (by norm_num)
      (by linarith only [two_m.lo])

theorem e_J₀_disk {z : ℂ} (hl : -1.29 ≤ z.im) (hu : z.im ≤ 0)
    {p : ℝ} (hp : p ∈ Icc 0 1) : ‖J₀ 1 z - (p : ℂ)‖ < 1.69 := by
  have ht := tan_range (x := z.im/2) (r := 0.645) (by linarith only [hl])
    (by linarith only [hu]) (by linarith [Real.pi_gt_three]) tangent645.le
  exact distance e hp (abs_lt.mpr
    ⟨by linarith only [hl,Real.pi_gt_three],by linarith only [hu,Real.pi_gt_three]⟩)
      ht e_Y.hi (by norm_num) (by norm_num) (by norm_num)
      (by linarith only [e_m.lo])

theorem two_overlap {z : ℂ} (hr : |z.re| ≤ 7.6)
    (hl : -2.13 - 0.062*|z.re| ≤ z.im) (hu : z.im ≤ -1.77) :
    -1.55 < (G (Real.log 2) z).im + θ (Real.log 2) ∧
    (G (Real.log 2) z).im + θ (Real.log 2) < -0.03 ∧
    ∀ p : ℝ, p ∈ Icc 0 1 →
      ‖exp ((Real.log 2 : ℝ)*J₀ (Real.log 2) z) - (p : ℂ)‖ < 1.93 := by
  have hz : z ∈ region := by
    rcases le_total |z.re| 3 with hm|hm
    · exact Or.inl (abs_le.mpr ⟨by linarith only [hm,hl],by linarith only [hu]⟩)
    · exact Or.inr hm
  obtain ⟨ha,hb⟩ := two.G_overlap_angles hz (by linarith only [hl,hr,Real.pi_gt_three]) hu
  have he : -1.55 < (G (Real.log 2) z).im + θ (Real.log 2) :=
    by linarith only [ha,hl,hr,two.theta.1]
  refine ⟨he,hb,fun p hp => ?_⟩
  rw [two.G_seam (region_chart hz)]
  apply two_J₀_disk _ _ hp <;> simp <;> linarith only [he,hb]

theorem e_overlap {z : ℂ} (hr : |z.re| ≤ 7.6)
    (hl : -1.889 - 0.097*|z.re| ≤ z.im) (hu : z.im ≤ -1.77) :
    -1.29 < (G 1 z).im + θ 1 ∧ (G 1 z).im + θ 1 < -0.03 ∧
    ∀ p : ℝ, p ∈ Icc 0 1 → ‖exp ((1 : ℂ)*J₀ 1 z) - (p : ℂ)‖ < 1.69 := by
  have hz : z ∈ region := by
    rcases le_total |z.re| 3 with hm|hm
    · exact Or.inl (abs_le.mpr ⟨by linarith only [hm,hl],by linarith only [hu]⟩)
    · exact Or.inr hm
  obtain ⟨ha,hb⟩ := e.G_overlap_angles hz (by linarith only [hl,hr,Real.pi_gt_three]) hu
  have he : -1.29 < (G 1 z).im + θ 1 := by linarith only [ha,hl,hr,e_bracket.theta.lo]
  refine ⟨he,hb,fun p hp => ?_⟩
  rw [← ofReal_one,e.G_seam (region_chart hz)]
  apply e_J₀_disk _ _ hp <;> simp <;> linarith only [he,hb]

end TetrationEnergy.Single.Fixed

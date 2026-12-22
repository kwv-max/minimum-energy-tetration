import TetrationEnergy.Single.Fixed.Branch.FixedGOverlap

/-! Substitution of the two height intervals into the strip estimates.
The hypotheses on the heights are explicit; the construction of the
basic coordinate is independent of these numerical implications. -/

set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Fixed
open Complex Gluing

namespace Gluing
open Real

structure Margins (L h T A B : ℝ) : Prop where
  slope : 0 ≤ A ∧ A ≤ 0.097
  axis : h + 0.54 < T
  shift : (T-h+0.005)/1.12 < B
  inside : B < 0.73*θ L
  core : h+A*8.5 < T
  small : (π+h+A*4.23-T)/1.12 < 2.43
  middle : (π+h+A*8.5-T)/1.12 < 2.81

theorem two_margins {h T : ℝ} (hh : h ∈ Set.Icc 0.581 0.60)
    (ht : T ∈ Set.Icc 1.298 1.306) : Margins (Real.log 2) h T 0.062 0.66 := by
  refine ⟨by norm_num,?_,?_,?_,?_,?_,?_⟩
  · linarith only [hh.2,ht.1]
  · rw [div_lt_iff₀ (by norm_num : (0 : ℝ) < 1.12)]
    linarith only [hh.1,ht.2]
  · linarith only [two.theta.1]
  · linarith only [hh.2,ht.1]
  · rw [div_lt_iff₀ (by norm_num : (0 : ℝ) < 1.12)]
    linarith only [hh.2,ht.1,pi_lt_d4]
  · rw [div_lt_iff₀ (by norm_num : (0 : ℝ) < 1.12)]
    linarith only [hh.2,ht.1,pi_lt_d4]

theorem e_margins {h T : ℝ} (hh : h ∈ Set.Icc 0.738 0.75)
    (ht : T ∈ Set.Icc 1.662 1.671) : Margins 1 h T 0.097 0.84 := by
  refine ⟨by norm_num,?_,?_,?_,?_,?_,?_⟩
  · linarith only [hh.2,ht.1]
  · rw [div_lt_iff₀ (by norm_num : (0 : ℝ) < 1.12)]
    linarith only [hh.1,ht.2]
  · linarith only [e_bracket.theta.lo]
  · linarith only [hh.2,ht.1]
  · rw [div_lt_iff₀ (by norm_num : (0 : ℝ) < 1.12)]
    linarith only [hh.2,ht.1,pi_lt_d4]
  · rw [div_lt_iff₀ (by norm_num : (0 : ℝ) < 1.12)]
    linarith only [hh.2,ht.1,pi_lt_d4]

namespace Margins
variable {L h T A B x η τ : ℝ} {z : ℂ}

theorem lower_core (m : Margins L h T A B) (hx : |x| ≤ 8.5) (ht : τ ≤ h+A*|x|) :
    τ < T := by
  linarith only [m.core,ht,mul_le_mul_of_nonneg_left hx m.slope.1]

theorem lower_input (m : Margins L h T A B) (hx : |x| ≤ 8.5)
    (hr : |x|/1.41 ≤ |z.re|) (hi : |z.im| ≤ (π+h+A*|x|-T)/1.12) :
    |z.im| < 2.81 ∧ z ∈ region := by
  have hm := m.middle
  have hs := m.small
  rw [div_lt_iff₀ (by norm_num : (0 : ℝ) < 1.12)] at hm hs
  rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 1.12)] at hi
  refine ⟨by linarith only [hm,hi,mul_le_mul_of_nonneg_left hx m.slope.1],?_⟩
  rcases le_total 3 |z.re| with hb|hb
  · exact Or.inr hb
  · rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 1.41)] at hr
    have hn : |x| ≤ 4.23 := by linarith only [hr,hb]
    exact Or.inl (by linarith only [hs,hi,mul_le_mul_of_nonneg_left hn m.slope.1])

theorem upper_input (m : Margins L h T A B)
    (hi : |z.im| ≤ (T-h+0.005)/1.12) : |z.im| < 0.73*θ L :=
  hi.trans_lt (m.shift.trans m.inside)

theorem lower_count (m : Margins L h T A B) {n : ℕ}
    (he : T-π ≤ η) (ht : τ ≤ h+A*|x|) (hn : n = 0 ∨ η+2*π*(n-1 : ℝ) ≤ τ) :
    (n : ℝ) ≤ steps |x| := by
  unfold steps
  rcases hn with rfl|hn
  · simp only [Nat.cast_zero]; positivity
  · have hp := mul_le_mul_of_nonneg_right pi_gt_d2.le (Nat.cast_nonneg (α := ℝ) n)
    linarith only [hn,he,ht,m.axis,hp,pi_lt_d4,abs_nonneg x,
      mul_le_mul_of_nonneg_right m.slope.2 (abs_nonneg x)]

end Margins
end Gluing

namespace Certificate
variable {L x : ℝ} {z w : ℂ}

theorem down_outer (h : Certificate L) {n : ℕ} (hx : 8.5 ≤ x)
    (hz : x/1.41 ≤ |z.re|) (hn : (n : ℝ) ≤ steps x) :
    5.5 < |((down L)^[n] z).re| := by
  have hr := (h.down_iterate_bound hx hz hn).1
  rcases le_or_gt n 1 with hm|hm
  · have he : (n : ℝ) ≤ 1 := by exact_mod_cast hm
    have hu : 6 ≤ x/1.41 := by
      rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 1.41)]
      linarith only [hx]
    linarith only [hu,hr,he]
  · have he : (2 : ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n from hm)
    have hb := radius_bound hx
    unfold radius at hb
    unfold steps at hb hn
    linarith only [he,hb,hr,hn]

theorem up_outer (h : Certificate L) (hw : |(w-(θ L : ℂ)*I).im| ≤ 0.73*θ L)
    (hx : 8.5 ≤ x) (hr : x/1.41 ≤ |w.re|) : 5.5 < |(up L w).re| := by
  have hu : 6 ≤ x/1.41 := by
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 1.41)]
    linarith only [hx]
  let t := w-(θ L : ℂ)*I
  have he : t.re = w.re := by simp [t]
  rw [← he] at hr
  have hd := (h.GI_bounds hw).1
  change |(GI L t - t).re| < 0.7 at hd
  rw [sub_re] at hd
  have hv := norm_le_norm_sub_add t.re (GI L t).re
  rw [norm_sub_rev] at hv
  simp only [Real.norm_eq_abs] at hv
  have hh : 3 ≤ |(GI L t).re| := by linarith only [hv,hr,hu,hd]
  have hb := (abs_re_le_norm _).trans_lt (h.G_end_bounds hh).1
  rw [sub_re,(h.G_GI hw).1] at hb
  change |t.re - (GI L t).re| < 0.42 at hb
  have ha := norm_le_norm_sub_add t.re (GI L t).re
  simp only [Real.norm_eq_abs] at ha
  rw [up_re]
  change 5.5 < |(GI L t).re|
  linarith only [ha,hr,hu,hb]

end Certificate
end TetrationEnergy.Single.Fixed

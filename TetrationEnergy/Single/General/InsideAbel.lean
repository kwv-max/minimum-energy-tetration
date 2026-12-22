import TetrationEnergy.Single.Kneser.KneserRealBridgeBase

/-! # The real Abel function from the interior sewing

The argument uses only the certificate and the Abel function of the
interior sewing. The exponential carries the initial interval to the
real radius of the lens. The seam identity holds as a complex germ,
so the two real formulas glue analytically at the chord.
-/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single
open Set Filter Topology Complex Fixed Orbit

variable {L x : ℝ} {A : ℂ → ℂ} {a : ℝ → ℝ}

namespace IsKneserAbel
variable (q : IsKneserAbel L A) (h : Certificate L)
include q h

/-- The boundary identity extends off the chord by uniqueness of the
analytic germs of the normalized interior sewing. -/
theorem step_germ {z : ℂ} (hz : z ∈ fundamental L)
    (he : exp ((L:ℂ)*z) ∈ fundamental L) :
    ∀ᶠ w in 𝓝 z, A (exp ((L:ℂ)*w)) = A w + 1 := by
  obtain ⟨u,hu⟩ := Weld.inside_exists h
  have p := (inside_sewing h hu).kneser h
  obtain ⟨t,ht⟩ := fundamental_step h hz he
  have hs := coreAbel_seam h (Weld.ψ L u) t
  rw [ht] at hs
  have hc : ContinuousAt (fun w : ℂ => exp ((L:ℂ)*w)) z := by fun_prop
  filter_upwards [q.germ_eq h p hz,hc.eventually (q.germ_eq h p he),hs] with w hw hw' hs'
  rw [hw',hw,hs']

theorem real_germ (hx : m L ≤ x) :
    abelReal L A =ᶠ[𝓝 x] fun t : ℝ => (A t).re := by
  rcases hx.eq_or_lt with rfl|hx'
  · have hm := (fundamental_real h).mpr
      (left_mem_Icc.mpr (h.m_range.2.trans (radius_gt h)).le)
    have he := exp_mem_lens h (right_mem_Icc.mpr h.m_range.1.le)
    rw [lens_eq_fundamental h] at he
    filter_upwards [continuous_ofReal.continuousAt.eventually (q.step_germ h hm he)]
      with y hy
    simp only [abelReal,hy,add_re,one_re,add_sub_cancel_right,ite_self]
  filter_upwards [lt_mem_nhds hx'] with y hy using if_neg (not_lt.mpr hy.le)

private theorem restriction_regular (hx : (x : ℂ) ∈ fundamental L) :
    AnalyticAt ℝ (fun t : ℝ => (A t).re) x ∧
      deriv (fun t : ℝ => (A t).re) x ≠ 0 := by
  have ha := q.analytic _ hx
  have hr := q.deriv_reflect h hx
  rw [conj_ofReal] at hr
  have hd : HasDerivAt (fun t : ℝ => (A t).re) (deriv A x).re x :=
    reCLM.hasFDerivAt.comp_hasDerivAt _ ha.differentiableAt.hasDerivAt.comp_ofReal
  refine ⟨ha.re_ofReal,fun he => q.deriv_ne_zero h hx ?_⟩
  rw [← conj_eq_iff_re.mp hr.symm,← hd.deriv,he,ofReal_zero]

theorem real_regular (hx : x ∈ Icc (0:ℝ) 1) :
    AnalyticAt ℝ (abelReal L A) x ∧ deriv (abelReal L A) x ≠ 0 := by
  rcases lt_or_ge x (m L) with hx'|hx'
  · have he := real_exp_mem_lens h ⟨hx.1,hx'.le⟩
    rw [lens_eq_fundamental h] at he
    obtain ⟨ha,hd⟩ := q.restriction_regular h he
    have hg : abelReal L A =ᶠ[𝓝 x] fun t => (A (Real.exp (L*t))).re - 1 := by
      filter_upwards [gt_mem_nhds hx'] with t ht
      rw [abelReal,if_pos ht,ofReal_exp,ofReal_mul]
    have hc : AnalyticAt ℝ (fun t => Real.exp (L*t)) x :=
      (analyticAt_const.mul analyticAt_id).rexp
    have ht := ((hasDerivAt_id' x).const_mul L).exp
    have hh := (ha.differentiableAt.hasDerivAt.comp x ht).sub_const 1
    refine ⟨((ha.comp (f := fun t => Real.exp (L*t)) hc).sub analyticAt_const).congr hg.symm,?_⟩
    exact (hg.deriv_eq.trans hh.deriv).trans_ne
      (mul_ne_zero hd (mul_ne_zero (Real.exp_pos _).ne' (mul_ne_zero h.root.Lpos.ne' one_ne_zero)))
  have hm := (fundamental_real h).mpr ⟨hx',hx.2.trans (radius_gt h).le⟩
  obtain ⟨ha,hd⟩ := q.restriction_regular h hm
  have he := q.real_germ h hx'
  exact ⟨ha.congr he.symm,he.deriv_eq.trans_ne hd⟩

theorem real_of_certificate : IsKneserReal L (abelReal L A) :=
  ⟨fun _ hx => (q.real_regular h hx).1,A,q,
    fun _ hx => (q.univalent h).real_value h ⟨hx.1,hx.2.trans (radius_gt h).le⟩⟩

theorem real_ends : abelReal L A 0 = -1 ∧ abelReal L A 1 = 0 := by
  simp [abelReal,h.m_range.1,not_lt.mpr h.m_range.2.le,q.normalized]

theorem real_deriv_pos (hx : x ∈ Icc (0:ℝ) 1) : 0 < deriv (abelReal L A) x := by
  have ha := (q.real_of_certificate h).analytic
  obtain ⟨t,ht,he⟩ := exists_deriv_eq_slope (abelReal L A) zero_lt_one ha.continuousOn
    (fun y hy => (ha y (Ioo_subset_Icc_self hy)).differentiableAt.differentiableWithinAt)
  have hp : 0 < deriv (abelReal L A) t := by
    rw [he,(q.real_ends h).1,(q.real_ends h).2]
    norm_num
  by_contra! hn
  obtain ⟨y,hy,h₀⟩ := isPreconnected_Icc.intermediate_value hx (Ioo_subset_Icc_self ht)
    ha.deriv.continuousOn (show (0:ℝ) ∈ Icc _ _ from ⟨hn,hp.le⟩)
  exact (q.real_regular h hy).2 h₀

end IsKneserAbel

theorem exists_kneser_real_of_certificate (h : Certificate L) : ∃ a, IsKneserReal L a := by
  obtain ⟨A,q⟩ := exists_kneser_abel h
  exact ⟨_,q.real_of_certificate h⟩

theorem kneser_spec_of_certificate (h : Certificate L) : IsKneserReal L (kneser L) :=
  Classical.epsilon_spec (exists_kneser_real_of_certificate h)

theorem IsKneserReal.data_of_certificate (q : IsKneserReal L a) (h : Certificate L) :
    a 0 = -1 ∧ a 1 = 0 ∧ ∀ t ∈ Icc (0:ℝ) 1, 0 < deriv a t := by
  obtain ⟨A,r⟩ := exists_kneser_abel h
  have s := r.real_of_certificate h
  have he := q.unique h s
  refine ⟨(he (left_mem_Icc.mpr zero_le_one)).trans (r.real_ends h).1,
    (he (right_mem_Icc.mpr zero_le_one)).trans (r.real_ends h).2,fun t ht => ?_⟩
  rw [q.deriv_eq h s ht]
  exact r.real_deriv_pos h ht

theorem kneser_data_of_certificate (h : Certificate L) :
    kneser L 0 = -1 ∧ kneser L 1 = 0 ∧ ∀ t ∈ Icc (0:ℝ) 1, 0 < deriv (kneser L) t :=
  (kneser_spec_of_certificate h).data_of_certificate h

end TetrationEnergy.Single

import TetrationEnergy.Single.General.InsideAbel

/-! # Real heights on the lens from an interior certificate

The unit segment has heights in [−1,0]. Its exponential image up to
the circular edge has heights in [0,1), with strict upper bound since
the chord crosses the real axis before 1.
-/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single
open Set Filter Topology Complex Fixed Orbit

variable {L x : ℝ} {A : ℂ → ℂ} {a : ℝ → ℝ}

theorem IsKneserReal.strictMono_of_certificate (q : IsKneserReal L a) (h : Certificate L) :
    StrictMonoOn a (Icc 0 1) :=
  strictMonoOn_of_deriv_pos (convex_Icc _ _) q.analytic.continuousOn
    (fun _ hx => (q.data_of_certificate h).2.2 _ (interior_subset hx))

theorem IsKneserReal.bijective_of_certificate (q : IsKneserReal L a) (h : Certificate L) :
    BijOn a (Icc 0 1) (Icc (-1) 0) := by
  have hm := q.strictMono_of_certificate h
  have he := q.analytic.continuousOn.image_Icc_of_monotoneOn zero_le_one hm.monotoneOn
  rw [(q.data_of_certificate h).1,(q.data_of_certificate h).2.1] at he
  rw [← he]
  exact hm.injOn.bijOn_image

namespace IsKneserAbel
variable (q : IsKneserAbel L A) (h : Certificate L)
include q h

theorem real_eq_of_certificate (hx : x ∈ Icc (m L) 1) :
    A x = (kneser L x : ℂ) := by
  have hr := (q.univalent h).real_value h
    (show x ∈ Icc (m L) ‖P L‖ from ⟨hx.1,hx.2.trans (radius_gt h).le⟩)
  rw [hr,(q.real_of_certificate h).unique h (kneser_spec_of_certificate h)
    ⟨h.m_range.1.le.trans hx.1,hx.2⟩]

theorem real_initial_of_certificate (hx : x ∈ Icc 0 (m L)) :
    A (Real.exp (L*x)) = ((kneser L x + 1 : ℝ) : ℂ) := by
  have he := real_exp_mem_lens h hx
  rw [lens_eq_fundamental h] at he
  rcases hx.2.eq_or_lt with rfl|hx'
  · have hm := (fundamental_real h).mpr
      (left_mem_Icc.mpr (h.m_range.2.trans (radius_gt h)).le)
    have ht := q.real_eq_of_certificate h (left_mem_Icc.mpr h.m_range.2.le)
    rw [ofReal_exp,ofReal_mul] at he ⊢
    rw [q.step _ hm he,ht,ofReal_add,ofReal_one]
  have hr := q.reflect h he
  rw [conj_ofReal] at hr
  have hy : x ∈ Icc (0:ℝ) 1 := ⟨hx.1,hx'.le.trans h.m_range.2.le⟩
  rw [← (q.real_of_certificate h).unique h (kneser_spec_of_certificate h) hy,
    abelReal,if_pos hx',← ofReal_mul,← ofReal_exp,sub_add_cancel]
  exact (conj_eq_iff_re.mp hr.symm).symm

theorem real_range_of_certificate (hx : x ∈ Icc (m L) ‖P L‖) :
    A x = ((A x).re : ℂ) ∧ (A x).re ∈ Ioo (-1:ℝ) 1 ∧ (x ≤ 1 → (A x).re ≤ 0) := by
  have hr := q.reflect h ((fundamental_real h).mpr hx)
  rw [conj_ofReal] at hr
  have hk := kneser_spec_of_certificate h
  have hm := hk.strictMono_of_certificate h
  have hb := (hk.bijective_of_certificate h).mapsTo
  have ht := hk.data_of_certificate h
  have hp := h.m_range.1.trans_le hx.1
  refine ⟨(conj_eq_iff_re.mp hr.symm).symm,?_,?_⟩
  · rcases le_total x 1 with hx'|hx'
    · have hy : x ∈ Icc (0:ℝ) 1 := ⟨hp.le,hx'⟩
      rw [q.real_eq_of_certificate h ⟨hx.1,hx'⟩,ofReal_re]
      exact ⟨ht.1.symm.trans_lt (hm (left_mem_Icc.mpr zero_le_one) hy hp),
        (hb hy).2.trans_lt zero_lt_one⟩
    let y := Real.log x / L
    have hy : y ∈ Icc 0 (m L) := by
      refine ⟨div_nonneg (Real.log_nonneg hx') h.root.Lpos.le,(div_le_iff₀ h.root.Lpos).mpr ?_⟩
      rw [mul_comm,← Real.exp_le_exp,Real.exp_log hp,← radius h]
      exact hx.2
    have ha := q.real_initial_of_certificate h hy
    rw [show L*y = Real.log x from mul_div_cancel₀ _ h.root.Lpos.ne',Real.exp_log hp] at ha
    have hy₁ := hy.2.trans_lt h.m_range.2
    have hy' : y ∈ Icc (0:ℝ) 1 := ⟨hy.1,hy₁.le⟩
    have hn := (hm hy' (right_mem_Icc.mpr zero_le_one) hy₁).trans_eq ht.2.1
    rw [ha,ofReal_re]
    exact ⟨by linarith [(hb hy').1],by linarith⟩
  intro hx'
  rw [q.real_eq_of_certificate h ⟨hx.1,hx'⟩,ofReal_re]
  exact (hb ⟨hp.le,hx'⟩).2

end IsKneserAbel

end TetrationEnergy.Single

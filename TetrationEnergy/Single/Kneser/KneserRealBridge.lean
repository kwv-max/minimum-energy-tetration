import TetrationEnergy.Single.Kneser.KneserRealBridgeBase
import TetrationEnergy.Single.Height.Heights

/-! The real diameter of the physical lens is inverted by the normalized
real height solution, also at the chord and at the circular edge. -/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single
open Set Fixed Orbit

variable {L x : ℝ} {A : ℂ → ℂ}

theorem kneser_height_left (hl : L = Real.log 2 ∨ L = 1) (hx : x ∈ Icc (0:ℝ) 1) :
    heightExtension L (kneserInverse L) (kneser L x) = x := by
  rw [heightExtension_base L (((kneser_spec hl).bijective hl).mapsTo hx)]
  exact (kneser_inverse hl).2.1.1 hx

namespace UnivalentAbel
variable (q : UnivalentAbel L A) (hl : L = Real.log 2 ∨ L = 1)
include q hl

/-- The real representative obeys the equation up to the chord. -/
theorem abel_real_step (hx : x ∈ Icc 0 (m L)) :
    abelReal L A (Real.exp (L*x)) = abelReal L A x + 1 := by
  have h := certificate_of_base hl
  have he : m L ≤ Real.exp (L*x) :=
    h.m_range.2.le.trans (Real.one_le_exp_iff.mpr (mul_nonneg h.root.Lpos.le hx.1))
  rw [q.abel_real_eq hl (show x ∈ Icc (0:ℝ) 1 from ⟨hx.1,hx.2.trans h.m_range.2.le⟩),
    abelReal,if_neg (not_lt.mpr he),q.real_initial hl hx,Complex.ofReal_re]

theorem real_height (hx : x ∈ Icc (m L) ‖P L‖) :
    (A x).re ∈ Ioo (-1:ℝ) 1 ∧ heightExtension L (kneserInverse L) (A x).re = x := by
  have h := certificate_of_base hl
  have hb := (kneser_spec hl).bijective hl
  have ht := (kneser_spec hl).data hl
  have hx' := h.m_range.1.trans_le hx.1
  rcases le_total x 1 with hu|hu
  · have hy : x ∈ Icc (0:ℝ) 1 := ⟨hx'.le,hu⟩
    have hr := hb.mapsTo hy
    rw [q.real_value h hx,Complex.ofReal_re,q.abel_real_eq hl hy]
    refine ⟨⟨hr.1.lt_of_ne ?_,hr.2.trans_lt zero_lt_one⟩,kneser_height_left hl hy⟩
    exact fun he => hx'.ne (hb.injOn (left_mem_Icc.mpr zero_le_one) hy (ht.1.trans he))
  let y := Real.log x / L
  have hy : y ∈ Icc 0 (m L) := by
    refine ⟨div_nonneg (Real.log_nonneg hu) h.root.Lpos.le,(div_le_iff₀ h.root.Lpos).mpr ?_⟩
    rw [mul_comm,← Real.exp_le_exp,Real.exp_log hx',← radius h]
    exact hx.2
  have he : Real.exp (L*y) = x := by
    rw [show L*y = Real.log x from mul_div_cancel₀ _ h.root.Lpos.ne',Real.exp_log hx']
  have ha := q.real_initial hl hy
  rw [he] at ha
  have hy' : y ∈ Icc (0:ℝ) 1 := ⟨hy.1,hy.2.trans h.m_range.2.le⟩
  have hr := hb.mapsTo hy'
  have hn : kneser L y < 0 := hr.2.lt_of_ne fun hz =>
    (hy.2.trans_lt h.m_range.2).ne (hb.injOn hy' (right_mem_Icc.mpr zero_le_one)
      (hz.trans ht.2.1.symm))
  rw [ha,Complex.ofReal_re,(kneser_height_solution hl).step _ (by linarith [hr.1]),
    kneser_height_left hl hy']
  exact ⟨⟨by linarith [hr.1],by linarith⟩,he⟩

theorem real_inverse : ∀ x ∈ Icc (m L) ‖P L‖,
    A x = ((A x).re : ℂ) ∧ heightExtension L (kneserInverse L) (A x).re = x := by
  intro x hx
  refine ⟨?_,(q.real_height hl hx).2⟩
  rw [q.real_value (certificate_of_base hl) hx,Complex.ofReal_re]

theorem real_bounds : ∀ x ∈ Icc (m L) ‖P L‖, -1 < (A x).re ∧ (A x).re < 1 :=
  fun _ hx => (q.real_height hl hx).1

end UnivalentAbel
end TetrationEnergy.Single

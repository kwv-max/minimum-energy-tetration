import TetrationEnergy.Single.Slit.Represent
import TetrationEnergy.Single.Slit.IterateDomain
import TetrationEnergy.Single.Kneser.KneserRealBridge

/-! The real cut begins exactly where a logarithm would meet zero.
A nonreal height never has a real representative. -/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Slit
open Set Filter Topology Complex Fixed Orbit
open scoped Real ComplexConjugate

variable {L : ℝ} {A : ℂ → ℂ} {z x : ℂ} {n : ℤ}


theorem Represents.imag (hr : Represents L A z x n) : z.im = (A x).im := by
  rw [hr.2,add_im,intCast_im,add_zero]

theorem Represents.reflect (q : IsKneserAbel L A) (h : Certificate L)
    (hr : Represents L A z x n) : Represents L A (conj z) (conj x) n := by
  refine ⟨(half_condition h).mpr ?_,?_⟩
  · rw [conj_re,norm_conj]
    exact (half_condition h).mp hr.1
  · rw [q.reflect h (half_fundamental h hr.1),hr.2,map_add,map_intCast]

theorem Represents.allowed (q : IsKneserAbel L A) (hl : L = Real.log 2 ∨ L = 1)
    (hr : Represents L A z x n) (hz : z ∈ domain) : Allowed n x := by
  have h := certificate_of_base hl
  by_cases hi : x.im ≠ 0
  · exact Or.inr (Or.inl hi)
  have he : (x.re:ℂ) = x := ext rfl (not_ne_iff.mp hi).symm
  have hx := (half_condition h).mp hr.1
  have hfr : x.re ∈ Icc (m L) ‖P L‖ :=
    ⟨hx.1,(re_le_norm _).trans hx.2.le⟩
  have hv := q.univalent h
  have hu := (hv.real_bounds hl x.re hfr).2
  have hu' := (hv.real_inverse hl x.re hfr).1
  rw [he] at hu hu'
  have hzi : z.im = 0 := hr.imag.trans (congrArg im hu')
  have hzr := Or.resolve_right (show -2 < z.re ∨ z.im ≠ 0 from hz) (not_not.mpr hzi)
  rw [hr.2,add_re,intCast_re] at hzr
  have hn : -3 < n := by exact_mod_cast (by linarith : (-3:ℝ) < (n:ℝ))
  rcases show 0 ≤ n ∨ n = -1 ∨ n = -2 by omega with hn|hn|hn
  · exact Or.inl hn
  · exact Or.inr (Or.inr (Or.inl ⟨hn,h.m_range.1.trans_le hx.1⟩))
  · refine Or.inr (Or.inr (Or.inr ⟨hn,?_⟩))
    by_contra! hs
    have he' := hv.real_value h hfr
    have ham : abelReal L A x.re = kneser L x.re :=
      hv.abel_real_eq hl ⟨h.m_range.1.le.trans hx.1,hs⟩
    rw [he,ham] at he'
    rw [he',ofReal_re,hn] at hzr
    norm_num at hzr
    exact (not_lt_of_ge (((kneser_spec hl).bijective hl).mapsTo
      (show x.re ∈ Icc (0:ℝ) 1 from ⟨h.m_range.1.le.trans hx.1,hs⟩)).2) (by linarith)

end TetrationEnergy.Single.Slit

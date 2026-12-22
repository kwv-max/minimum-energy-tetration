import TetrationEnergy.Single.KneserCriterion
import TetrationEnergy.Single.Orbit.OrbitAgreement
import TetrationEnergy.Single.Seams.SignWeldAtlas

/-! Construct the unique normalized complex Abel coordinate and its
real continuation from the two welding solutions. -/
noncomputable section
namespace TetrationEnergy.Single
open Set Filter Topology Complex Fixed Orbit
open scoped Real

variable {L T : ℝ} {σ ψ D A : ℂ → ℂ} {a : ℝ → ℝ}

theorem certificate_of_base (hl : L = Real.log 2 ∨ L = 1) : Certificate L := by
  rcases hl with rfl | rfl
  · exact Fixed.two
  · exact Fixed.e

theorem Orbit.Sewing.kneser (p : Sewing L ψ D) (h : Certificate L) :
    IsKneserAbel L (coreAbel L ψ) :=
  ⟨fun _ hx => (p.coreAbel_regular h hx).1,coreAbel_one L ψ,
    fun _ hx hy => coreAbel_step h ψ hx hy,p.coreAbel_periodic_bijective h⟩

theorem exists_kneser_abel (h : Certificate L) : ∃ A, IsKneserAbel L A := by
  obtain ⟨v,hv⟩ := Weld.inside_exists h
  exact ⟨_,(inside_sewing h hv).kneser h⟩

theorem IsKneserAbel.translates (q : IsKneserAbel L A) (h : Certificate L) (w : ℂ) :
    ∃ x ∈ fundamental L, ∃ n : ℤ, w = A x + n := by
  obtain ⟨v,hv⟩ := Weld.inside_exists h
  have p := inside_sewing h hv
  obtain ⟨x,hx,n,hn⟩ := p.coreAbel_translates h w
  exact ⟨x,hx,n,by rw [q.unique h (p.kneser h) hx,← hn]⟩

theorem Orbit.Shape.real_kneser (s : Shape L T σ) (p : Sewing L ψ D) :
    IsKneserReal L (fun x => alpha L T σ ψ x - 1) := by
  refine ⟨fun x hx => (s.alpha_analytic p (s.segment x hx)).sub analyticAt_const,
    _,p.kneser s.certificate,?_⟩
  intro x hx
  exact s.coreAbel_real p ⟨hx.1,hx.2.trans (radius_gt s.certificate).le⟩

theorem exists_kneser_real (hl : L = Real.log 2 ∨ L = 1) : ∃ a, IsKneserReal L a := by
  obtain ⟨u,c,v,h,_,p,s,_⟩ := Weld.stripAtlas_exists hl
  exact ⟨_,s.real_kneser (inside_sewing h p)⟩

/-- The values and all derivatives of this representative on [0,1]
are fixed by the complex criterion for L = log 2 or L = 1. -/
def kneser (L : ℝ) : ℝ → ℝ := Classical.epsilon (IsKneserReal L)

theorem kneser_spec (hl : L = Real.log 2 ∨ L = 1) : IsKneserReal L (kneser L) :=
  Classical.epsilon_spec (exists_kneser_real hl)

theorem IsKneserReal.data (q : IsKneserReal L a) (hl : L = Real.log 2 ∨ L = 1) :
    a 0 = -1 ∧ a 1 = 0 ∧ (∀ x ∈ Icc (0:ℝ) 1, 0 < deriv a x) := by
  obtain ⟨u,c,v,h,_,p,s,_⟩ := Weld.stripAtlas_exists hl
  have hp := inside_sewing h p
  have hh := s.real_kneser hp
  have he := q.unique h hh
  refine ⟨?_,?_,fun x hx => ?_⟩
  · simpa using he (left_mem_Icc.mpr zero_le_one)
  · simpa [s.alpha_one] using he (right_mem_Icc.mpr zero_le_one)
  · rw [q.deriv_eq h hh hx,deriv_sub_const]
    exact s.alpha_pos hp hx

end TetrationEnergy.Single

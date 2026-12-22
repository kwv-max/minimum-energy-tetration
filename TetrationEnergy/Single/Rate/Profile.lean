import TetrationEnergy.Single.Rate.Parameters
import TetrationEnergy.Single.Rate.Reference.EndControl
import TetrationEnergy.Single.Rate.Reference.EndExtension

/-! Unconditional construction of the normalized reference profile with
a holomorphic remainder on a collar of both arcs. -/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Rate
open Set Filter Topology Real
open Complex (I)
open scoped ComplexConjugate

variable {L κ T d u δ ν M : ℝ} {X U W S H F : ℂ → ℂ} {D : ℝ → ℝ}


theorem profile_exists (h : Atlas L κ T d u δ X U W D) (hL : 0 < L)
    (q : Parameters d u δ ν) :
    ∃ H S, Profile L T d X H S ∧ (∀ x ∈ Icc (0:ℝ) 1, H x = ↑(D 0 / D x)) ∧
      EndExpansion T ν S := by
  obtain ⟨H,F,hf,hx⟩ := reference_exists h hL q.horizontal q.vertical
  let S := continuation L T X H
  have he : EqOn S F disk := continuation_eq h.inside hL hf.left hf.right
  have ha := continuation_analytic h hL hf.physical hf.analytic hf.left hf.right
  have hs := continuation_symmetry he ha hf.symmetry
  have hT := h.inside.angle
  have hy := Strip.rightChart h.inside hL
  obtain ⟨p⟩ := EndParam.construct hT h.common
  obtain ⟨a,b,hl,hr,hw⟩ := innerBand q.shift
  obtain ⟨B,hB,hg⟩ := hf.growth
  have hb := p.velocity_bound hl hr (by linarith [q.shift.1]) hB hg
  have hc := p.series_of_bound q.shift.1 hw q.period q.positive hl hr
    (fun _ hw => h.inside.analytic _ (ball_subset_away T hw))
    (fun _ hw => hy.analytic _ (ball_subset_away T hw))
    (fun _ hw => hy.nonzero _ (ball_subset_away T hw)) hf.left hf.right hf.analytic hb
  have ht : EndExpansion T ν S := by
    simpa only [q.formula,sub_add_cancel] using
      (hc.congr he.symm).expansion (zero_lt_one.trans q.positive) ha
  have hc' := ht.control hT (by linarith [q.exponent]) ha hs
  refine ⟨H,S,⟨hf.physical,hf.normalized,ha,corner_weaken hc'
    (by linarith [q.lower]),hs,?_,?_⟩,hx,ht⟩
  · intro w hw
    rw [he hw]
    exact ((div_eq_iff (h.inside.regular _ (ball_subset_away T hw))).mpr (hf.left _ hw)).symm
  · intro w hw
    rw [he hw]
    exact ((div_eq_iff (hy.nonzero _ (ball_subset_away T hw))).mpr (hf.right _ hw)).symm

end TetrationEnergy.Single.Rate

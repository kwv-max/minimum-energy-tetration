import TetrationEnergy.Single.Rate.Basic

/-!
# The two subtracted disk fields

Subtracting the reference profile retains the corner exponent. Hence
both fields have a continuous extension across the two corners and are
controlled by the common weighted boundary integral at every order.
-/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Rate
open Set Filter Topology Real MeasureTheory
variable {L T d p : ℝ} {X H S F G : ℂ → ℂ} {n : ℕ}

theorem control_sub (hF : CornerControl T p F) (hG : CornerControl T p G) :
    CornerControl T p (F - G) := by
  refine ⟨hF.1.sub hG.1,fun a ha => ?_⟩
  obtain ⟨C,hC⟩ := hF.2 a ha
  obtain ⟨D,hD⟩ := hG.2 a ha
  refine ⟨C+D,?_⟩
  filter_upwards [hC,hD] with z hz hw
  rw [Pi.sub_apply,add_mul]
  exact (norm_sub_le _ _).trans (add_le_add hz hw)

variable (h : DiskGeometry T d X) (hL : 0 < L) (hs : Profile L T d X H S)
include h hL hs

theorem controls (v : Data n) :
    CornerControl T (1-d) (first X S v) ∧ CornerControl T (1-d) (second L X S v) := by
  obtain ⟨hA,hB⟩ := h.controls hL v
  exact ⟨control_sub hA hs.control,control_sub hB hs.control⟩

theorem density_integrable (v : Data n) :
    IntervalIntegrable (density L T X S v) volume 0 (2*π) := by
  obtain ⟨hA,hB⟩ := controls h hL hs v
  have hp := sub_pos.mpr h.exponent
  apply ((hA.trace_integrable h.angle hp).add (hB.trace_integrable h.angle hp)).congr
  intro t _
  simp only [density,Arc.weighted,Arc.mass,add_div]

theorem fields_differentiable (v : Data n) :
    DifferentiableOn ℂ (first X S v) disk ∧
      DifferentiableOn ℂ (second L X S v) disk := by
  obtain ⟨hA,hB⟩ := (h.diskTrace hL).fields_differentiable hL v
  have hd := hs.analytic.differentiableOn.mono (ball_subset_away T)
  exact ⟨hA.sub hd,hB.sub hd⟩

theorem fields_growth (v : Data n) :
    DiskGrowth T (gauge L T X S n v) (first X S v) ∧
      DiskGrowth T (gauge L T X S n v) (second L X S v) := by
  obtain ⟨hA,hB⟩ := controls h hL hs v
  obtain ⟨hdA,hdB⟩ := fields_differentiable h hL hs v
  have hi := density_integrable h hL hs v
  have hp := sub_pos.mpr h.exponent
  constructor
  · apply (hA.extension hp).growth hdA hi
    filter_upwards with t
    exact div_le_div_of_nonneg_right (le_add_of_nonneg_right (sq_nonneg _)) (norm_nonneg _)
  apply (hB.extension hp).growth hdB hi
  filter_upwards with t
  exact div_le_div_of_nonneg_right (le_add_of_nonneg_left (sq_nonneg _)) (norm_nonneg _)

end TetrationEnergy.Single.Rate

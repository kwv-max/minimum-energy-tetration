import TetrationEnergy.Single.Geometry.MapsExtension

/-! Order of the four graph heights controls the finite pole and identifies
which open image contains each of the two inner seams. -/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Maps
open Set Filter Topology Real Warp
open Complex (I)
variable {L T : ℝ} {σ : ℂ → ℂ} {w v : ℂ}

structure Ordered (L T : ℝ) (σ : ℂ → ℂ) : Prop extends Extension L T σ where
  order : ∀ r, OrderAt σ T r

namespace Ordered

/-- Version with the central and tail bounds of §5 in place of graph order. -/
theorem of_bounds (e : Extension L T σ) {H : ℝ}
    (central : ∀ r, |r| ≤ 5.5 →
      profile σ r (T+π) - 2*π < H + 0.003*|r| ∧
      profile σ r (T-π) ∈ Ioo (H + 0.003*5.5 + 0.07) (-0.03) ∧
      profile σ r (T+2*π) - 2*π ∈ Ioo 0 (Fixed.θ L) ∧ Fixed.θ L < profile σ r T)
    (tail : ∀ r, 5.5 < |r| → ∀ y ∈ Ioo (T-π) (T+2*π),
      ((deriv σ (source σ r y))⁻¹).re ∈ Icc 1.07 1.48) : Ordered L T σ := by
  refine ⟨e, fun r => ?_⟩
  rcases le_or_gt |r| 5.5 with h|h
  · obtain ⟨h₁,h₂,h₃,h₄⟩ := central r h
    exact e.horizontal.central_order h h₁ h₂ h₃ h₄
  exact e.horizontal.tail_order _ (tail _ h)

variable (g : Ordered L T σ)
include g

theorem subX : regionX σ T ⊆ regionU σ T := by
  rw [← region_union g.order]
  exact subset_union_left

theorem subY : regionY σ T ⊆ regionU σ T := by
  rw [← region_union g.order]
  exact subset_union_right

theorem X_in_Y (hv : v.im = T+2*π) : down (σ v) ∈ regionY σ T := by
  have hm : v ∈ slab T := by
    rw [slab, closedFlat, mem_setOf, hv]
    constructor <;> linarith [pi_pos]
  have hr := g.horizontal.profile_recover hm
  rw [hv] at hr
  simp only [regionY, band, mem_setOf_eq, down_re, down_im, ← hr]
  exact ⟨(g.order _).overlap, (g.order _).last⟩

theorem Y_in_X (hv : v.im = T-π) : σ v ∈ regionX σ T := by
  have hm : v ∈ slab T := by
    rw [slab, closedFlat, mem_setOf, hv]
    constructor <;> linarith [pi_pos]
  have hr := g.horizontal.profile_recover hm
  rw [hv] at hr
  rw [regionX, band, mem_setOf, ← hr]
  exact ⟨(g.order _).first, (g.order _).overlap⟩

theorem pole_iff (hv : v ∈ closedFlat T (T+π)) :
    1 + Complex.exp (σ v) = 0 ↔ v = π*I := by
  constructor
  · intro he
    apply g.horizontal.chartZ g.order hv (pole_mem g.angle)
    rw [Function.comp_apply, Function.comp_apply, g.pole, Complex.exp_pi_mul_I]
    linear_combination he
  rintro rfl
  rw [g.pole, Complex.exp_pi_mul_I, add_neg_cancel]

theorem regularZ (hv : v ∈ closedFlat T (T+π)) (hn : v ≠ π*I) :
    1 + Complex.exp (σ v) ≠ 0 := mt (g.pole_iff hv).mp hn

theorem regularU (hw : w ∈ regionU σ T) : 1 + Complex.exp w ≠ 0 := by
  intro he
  have hm : Complex.exp w ∈ Complex.exp '' regionU σ T := mem_image_of_mem _ hw
  rw [exp_complement g.order] at hm
  apply hm.2
  refine ⟨σ (π*I), g.horizontal.closed_imageZ.mapsTo (pole_mem g.angle), ?_⟩
  rw [g.pole, Complex.exp_pi_mul_I]
  linear_combination -he

theorem regularX (hv : v ∈ closedFlat (T+π) (T+2*π)) :
    1 + Complex.exp (σ v) ≠ 0 := by
  rcases hv.1.eq_or_lt with h|h
  · have hz : v ∈ closedFlat T (T+π) := ⟨by linarith [pi_pos], h.ge⟩
    apply g.regularZ hz
    intro he
    rw [he, Complex.mul_I_im, Complex.ofReal_re] at h
    linarith [g.angle.1]
  rw [← Complex.exp_periodic.sub_eq (σ v)]
  apply g.regularU (w := down (σ v))
  rcases hv.2.eq_or_lt with h'|h'
  · exact g.subY (g.X_in_Y h')
  exact g.subX (g.horizontal.imageX.mapsTo (show v ∈ flat (T+π) (T+2*π) from ⟨h,h'⟩))

theorem regularY (hv : v ∈ closedFlat (T-π) T) :
    1 + Complex.exp (σ v) ≠ 0 := by
  rcases hv.2.eq_or_lt with h|h
  · have hz : v ∈ closedFlat T (T+π) := ⟨h.ge, by linarith [pi_pos]⟩
    apply g.regularZ hz
    intro he
    rw [he, Complex.mul_I_im, Complex.ofReal_re] at h
    linarith [g.angle.2]
  apply g.regularU
  rcases hv.1.eq_or_lt with h'|h'
  · exact g.subX (g.Y_in_X h'.symm)
  exact g.subY (g.horizontal.imageY.mapsTo (show v ∈ flat (T-π) T from ⟨h',h⟩))

theorem liftZ_pole (hw : w ∈ away T) :
    1 + Complex.exp (σ (liftZ T w)) = 0 ↔ w = 0 := by
  rw [g.pole_iff (liftZ_away g.angle hw)]
  constructor
  · intro he
    exact liftZ_inj g.angle hw (ball_subset_away _ (Metric.mem_ball_self zero_lt_one))
      (he.trans (liftZ_zero g.angle).symm)
  rintro rfl
  exact liftZ_zero g.angle

end Ordered
end TetrationEnergy.Single.Maps

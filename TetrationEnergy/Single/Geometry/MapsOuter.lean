import TetrationEnergy.Single.Geometry.MapsImage

/-! The unregularized map in the original exterior variable. It is
bijective on the closed exterior onto the complement of the open union.
Subtracting its linear term at infinity leaves a finite limit. -/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Maps
open Set Filter Topology Metric Real Warp Bornology
open Complex (I)
open scoped ComplexConjugate
variable {L T : ℝ} {σ : ℂ → ℂ} {w q : ℂ}

def finitePart (L T : ℝ) (σ : ℂ → ℂ) (q : ℂ) := U L T σ q / q
def outer (L T : ℝ) (σ : ℂ → ℂ) (w : ℂ) := finitePart L T σ w⁻¹

abbrev punctured := closedBall (0:ℂ) 1 \ {0}
abbrev exteriorDisk := {w : ℂ | 1 ≤ ‖w‖}

theorem exterior_ne (hw : w ∈ exteriorDisk) : w ≠ 0 :=
  norm_pos_iff.mp (zero_lt_one.trans_le hw)

theorem inv_bij : BijOn (fun w : ℂ => w⁻¹) exteriorDisk punctured := by
  refine ⟨?_, fun _ _ _ _ he => inv_injective he, ?_⟩
  · intro w hw
    refine ⟨?_,inv_ne_zero (exterior_ne hw)⟩
    rw [mem_closedBall_zero_iff, norm_inv]
    exact inv_le_one_of_one_le₀ hw
  intro q hq
  refine ⟨q⁻¹,?_,inv_inv _⟩
  change 1 ≤ ‖q⁻¹‖
  rw [norm_inv, one_le_inv₀ (norm_pos_iff.mpr hq.2)]
  exact mem_closedBall_zero_iff.mp hq.1

theorem exterior_away (hw : w ∈ exteriorDisk) (hc : w ∉ corners T) : w⁻¹ ∈ away T := by
  refine ⟨(inv_bij.mapsTo hw).1,?_⟩
  intro h
  apply hc
  rw [← inv_inv w]
  rcases h with h|h
  · rw [h, show (circleMap 0 1 T)⁻¹ = b T from a_inv _]
    exact Or.inr rfl
  rw [mem_singleton_iff.mp h, show (circleMap 0 1 (-T))⁻¹ = a T by
    change (b T)⁻¹ = a T
    rw [← a_inv T,inv_inv]]
  exact Or.inl rfl

theorem punctured_eq (T : ℝ) :
    punctured = insert (b T) (insert (a T) (away T \ {0})) := by
  ext q
  have ha : a T ∈ punctured := ⟨mem_closedBall_zero_iff.mpr (a_norm _).le,a_ne _⟩
  have hb : b T ∈ punctured := ⟨mem_closedBall_zero_iff.mpr (b_norm _).le,b_ne _⟩
  constructor
  · intro hq
    by_cases h : q ∈ corners T
    · rcases h with h|h
      · exact Or.inr (Or.inl h)
      exact Or.inl (mem_singleton_iff.mp h)
    exact Or.inr (Or.inr ⟨⟨hq.1,h⟩,hq.2⟩)
  rintro (rfl|rfl|hq)
  · exact hb
  · exact ha
  exact ⟨hq.1.1,hq.2⟩

namespace Ordered
variable (g : Ordered L T σ)
include g

theorem finitePart_eq (hq : q ∈ away T) (hn : q ≠ 0) :
    finitePart L T σ q = Z L T σ q := by
  rw [finitePart, g.U_eq hq hn, mul_div_cancel_left₀ _ hn]

theorem finitePart_continuous : ContinuousOn (finitePart L T σ) punctured :=
  (g.U_continuous.mono sdiff_subset).div continuousOn_id fun _ hq => hq.2

theorem outer_continuous : ContinuousOn (outer L T σ) exteriorDisk :=
  g.finitePart_continuous.comp
    (continuousOn_id.inv₀ fun _ hw => exterior_ne hw) inv_bij.mapsTo

theorem outer_analytic (hw : w ∈ exteriorDisk) (hc : w ∉ corners T) :
    AnalyticAt ℂ (outer L T σ) w := by
  have h : AnalyticAt ℂ (fun q : ℂ => q⁻¹) w := analyticAt_inv (exterior_ne hw)
  exact ((g.U_analytic (exterior_away hw hc)).comp h).div h (inv_ne_zero (exterior_ne hw))

theorem outer_deriv (hw : w ∈ exteriorDisk) (hc : w ∉ corners T) :
    deriv (outer L T σ) w = exteriorJac (U L T σ) w⁻¹ := by
  have hn := exterior_ne hw
  have h := (g.U_analytic (exterior_away hw hc)).differentiableAt.hasDerivAt.comp w
    (hasDerivAt_inv hn)
  have he : outer L T σ = fun v => v * (U L T σ ∘ Inv.inv) v := by
    ext v : 1
    rw [outer,finitePart,div_inv_eq_mul,mul_comm]
    rfl
  rw [he]
  refine ((hasDerivAt_id' w).mul h).deriv.trans ?_
  rw [exteriorJac, Function.comp_apply]
  field_simp
  ring

theorem outer_regular (hw : w ∈ exteriorDisk) (hc : w ∉ corners T) :
    deriv (outer L T σ) w ≠ 0 := by
  rw [g.outer_deriv hw hc]
  exact g.U_regular (exterior_away hw hc)

theorem outer_asymptotic :
    Tendsto (fun w => outer L T σ w - (capacity L T σ:ℂ)*w)
      (cobounded ℂ) (𝓝 (deriv (U L T σ) 0)) := by
  have ht := (Corner.analyticAt_dslope g.U_analytic_zero).continuousAt.tendsto.comp
    (tendsto_inv₀_cobounded (α := ℂ))
  rw [dslope_same] at ht
  apply ht.congr'
  filter_upwards [(tendsto_inv₀_cobounded' (α := ℂ)).eventually self_mem_nhdsWithin]
    with w hw
  change w⁻¹ ≠ 0 at hw
  rw [Function.comp_apply, dslope_of_ne _ hw, slope_def_field, g.U_zero,
    sub_zero, sub_div, div_inv_eq_mul, div_inv_eq_mul,outer,finitePart,div_inv_eq_mul]

end Ordered

namespace Welded
variable (g : Welded L T σ)
include g

theorem finitePart_bij :
    BijOn (finitePart L T σ) punctured (region L (X L T σ))ᶜ := by
  have h : BijOn (finitePart L T σ) (away T \ {0}) (Z L T σ '' (away T \ {0})) :=
    g.Z_inj.bijOn_image.congr fun _ hq => (g.finitePart_eq hq.1 hq.2).symm
  have ha : finitePart L T σ (a T) = conj (Fixed.P L) := by
    rw [finitePart,U,fill,if_pos rfl,mul_div_cancel_left₀ _ (a_ne T)]
  have hb : finitePart L T σ (b T) = Fixed.P L := by
    rw [finitePart,U,fill,if_neg (a_ne_b g.angle).symm,
      if_pos rfl,mul_div_cancel_left₀ _ (b_ne T)]
  have h' := h.insert (a := a T) (by
    rw [ha,g.Z_image]
    rintro ⟨v,hv,he⟩
    exact (J_ne_ends g.certificate (g.J_regularZ hv)).2 he)
  have h'' := h'.insert (a := b T) (by
    rw [hb,ha,g.Z_image]
    rintro (he|⟨v,hv,he⟩)
    · exact P_ne g.certificate he
    exact (J_ne_ends g.certificate (g.J_regularZ hv)).1 he)
  rw [punctured_eq T, g.region_complement, compl_compl]
  rwa [hb,ha] at h''

theorem outer_bij : BijOn (outer L T σ) exteriorDisk (region L (X L T σ))ᶜ :=
  g.finitePart_bij.comp inv_bij

theorem outer_arc (hw : ‖w‖ = 1) :
    outer L T σ w = if w.re < cos T then X L T σ w else image L (X L T σ) w := by
  rw [outer, finitePart, g.charts.boundary hw, arcChart]
  split <;> rfl

end Welded
end TetrationEnergy.Single.Maps

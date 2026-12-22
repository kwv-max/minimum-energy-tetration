import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Complex.Basic

/-! A rectangle identity for the pullback along the fibers.
The partial derivatives only have to be continuous on interior rectangles.
For rectangles reaching the edges, continuity of the two coefficients suffices. -/

set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Weld.Primitive
open MeasureTheory Set

variable {P Q K : ℝ → ℝ → ℂ} {x y a r s : ℝ}

theorem rectangle
    (hp : Continuous P.uncurry) (hq : Continuous Q.uncurry)
    (hk : ContinuousOn K.uncurry (uIcc x y ×ˢ uIcc r s))
    (hdp : ∀ t ∈ uIcc x y, ∀ v ∈ uIcc r s, HasDerivAt (P t) (K t v) v)
    (hdq : ∀ t ∈ uIcc x y, ∀ v ∈ uIcc r s,
      HasDerivAt (fun u => Q u v) (K t v) t) :
    (∫ t in x..y, P t s) - (∫ t in x..y, P t r) =
      (∫ v in r..s, Q y v) - (∫ v in r..s, Q x v) := by
  rw [← intervalIntegral.integral_sub ((hp.uncurry_right s).intervalIntegrable _ _)
      ((hp.uncurry_right r).intervalIntegrable _ _),
    ← intervalIntegral.integral_sub ((hq.uncurry_left y).intervalIntegrable _ _)
      ((hq.uncurry_left x).intervalIntegrable _ _)]
  calc
    _ = ∫ t in x..y, ∫ v in r..s, K t v := by
      apply intervalIntegral.integral_congr
      intro t ht
      symm
      apply intervalIntegral.integral_eq_sub_of_hasDerivAt (hdp t ht)
      exact (hk.comp (f := fun v => (t,v)) (by fun_prop)
        (fun _ hv => ⟨ht,hv⟩)).intervalIntegrable
    _ = ∫ v in r..s, ∫ t in x..y, K t v := by
      apply intervalIntegral_intervalIntegral_swap
      exact (hk.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)).mono_set
        (prod_mono uIoc_subset_uIcc uIoc_subset_uIcc)
    _ = _ := by
      apply intervalIntegral.integral_congr
      intro v hv
      apply intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht => hdq t ht v hv)
      exact (hk.comp (f := fun t => (t,v)) (by fun_prop)
        (fun _ ht => ⟨ht,hv⟩)).intervalIntegrable

def verticalIntegral (Q : ℝ → ℝ → ℂ) (x r : ℝ) : ℂ := ∫ v in (0:ℝ)..r, Q x v

theorem vertical_continuous (hq : Continuous Q.uncurry) :
    Continuous (verticalIntegral Q).uncurry :=
  intervalIntegral.continuous_parametric_primitive_of_continuous hq

theorem vertical_sub (hq : Continuous Q.uncurry) (x r s : ℝ) :
    verticalIntegral Q x s - verticalIntegral Q x r = ∫ v in r..s, Q x v := by
  unfold verticalIntegral
  exact sub_eq_iff_eq_add'.mpr (intervalIntegral.integral_add_adjacent_intervals
    ((hq.uncurry_left x).intervalIntegrable _ _) ((hq.uncurry_left x).intervalIntegrable _ _)).symm

/-- Move a rectangle to either edge by keeping the base on a fixed
interior line first. This avoids all assertions about boundary derivatives. -/
theorem rectangle_closed (ha : 0 < a)
    (hp : Continuous P.uncurry) (hq : Continuous Q.uncurry)
    (hk : ContinuousOn K.uncurry (univ ×ˢ Ioo 0 a))
    (hdp : ∀ t, ∀ v ∈ Ioo 0 a, HasDerivAt (P t) (K t v) v)
    (hdq : ∀ t, ∀ v ∈ Ioo 0 a, HasDerivAt (fun u => Q u v) (K t v) t)
    (x y : ℝ) (hr : r ∈ Icc 0 a) :
    (∫ t in x..y, P t r) - (∫ t in x..y, P t 0) =
      verticalIntegral Q y r - verticalIntegral Q x r := by
  let L (s : ℝ) := ∫ t in x..y, P t s
  let V (s : ℝ) := verticalIntegral Q y s - verticalIntegral Q x s
  have hL : Continuous L := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun s t => P t s) (hp.comp continuous_swap) x y
  have hV : Continuous V :=
    ((vertical_continuous hq).uncurry_left y).sub ((vertical_continuous hq).uncurry_left x)
  obtain ⟨b,hb⟩ := nonempty_Ioo.mpr ha
  have he : EqOn (fun s => L s - L b) (fun s => V s - V b) (Ioo 0 a) := by
    intro s hs
    have hbs : uIcc b s ⊆ Ioo 0 a := OrdConnected.uIcc_subset inferInstance hb hs
    have h₁ := rectangle (x := x) (y := y) (r := b) (s := s) hp hq
      (hk.mono (prod_mono (subset_univ _) hbs))
      (fun t _ v hv => hdp t v (hbs hv)) (fun t _ v hv => hdq t v (hbs hv))
    rw [← vertical_sub hq,← vertical_sub hq] at h₁
    change L s - L b = V s - V b
    unfold L V
    rw [h₁]
    abel
  have he' := he.closure (hL.sub continuous_const) (hV.sub continuous_const)
  rw [closure_Ioo ha.ne] at he'
  have h₀ : L 0 - L b = 0 - V b := by
    have ht : V 0 = 0 := by simp [V,verticalIntegral]
    rw [← ht]
    exact he' (left_mem_Icc.mpr ha.le)
  have h₁ : L r - L b = V r - V b := he' hr
  change L r - L 0 = V r
  calc
    _ = (L r - L b) - (L 0 - L b) := by abel
    _ = _ := by rw [h₀,h₁]; abel

end TetrationEnergy.Single.Weld.Primitive

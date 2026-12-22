import TetrationEnergy.Single.Geometry.MapsSeam

/-! The strip construction supplies every hypothesis of the two-chart
corner theorem. In particular there is no separate asymptotic expansion,
Hölder bound, or corner coordinate to be assumed. -/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Maps
open Set Filter Topology Metric Real Warp
open Complex (I)
open scoped ComplexConjugate
variable {L T y : ℝ} {σ : ℂ → ℂ} {w : ℂ}

theorem liftZ_reflect (hT : T ∈ Ioo (0 : ℝ) π) (hw : w ∈ away T) :
    liftZ T (conj w) = -conj (liftZ T w) := by
  simp [liftZ, level, logParam_reflect hT hw]
  ring

namespace Ordered
variable (g : Ordered L T σ)
include g

theorem Z_reflect (hw : w ∈ away T) : Z L T σ (conj w) = conj (Z L T σ w) := by
  simp only [Z, Function.comp_apply, liftZ_reflect g.angle hw,
    g.reflect _ (slabZ (liftZ_away g.angle hw)), J_reflect]

theorem U_reflect (hw : w ∈ away T) : U L T σ (conj w) = conj (U L T σ w) := by
  by_cases hz : w = 0
  · simp [hz,g.U_zero]
  rw [g.U_eq (Contour.conj_away hw) ((map_ne_zero _).mpr hz), g.U_eq hw hz, map_mul, g.Z_reflect hw]

theorem Y_analytic (hw : w ∈ away T) : AnalyticAt ℂ (image L (X L T σ)) w :=
  (analyticAt_const.mul (g.X_analytic hw)).cexp'

theorem Y_regular (hw : w ∈ away T) : deriv (image L (X L T σ)) w ≠ 0 := by
  have hd := ((g.X_analytic hw).differentiableAt.hasDerivAt.const_mul (L:ℂ)).cexp
  exact hd.deriv.trans_ne (mul_ne_zero (Complex.exp_ne_zero _)
    (mul_ne_zero (Complex.ofReal_ne_zero.mpr g.certificate.root.Lpos.ne') (g.X_regular hw)))

theorem Y_reflect (hw : w ∈ away T) :
    image L (X L T σ) (conj w) = conj (image L (X L T σ) w) := by
  simp [image, g.X_reflect hw, ← Complex.exp_conj]

end Ordered

theorem delta_mem (x : ℝ) (hy : y ∈ Icc (0:ℝ) π) : Strip.delta x y ∈ Strip.closedStrip := by
  simpa [Strip.delta,Strip.closedStrip] using hy

theorem liftX_chi (hT : T ∈ Ioo (0:ℝ) π) (hw : w ∈ Strip.closedStrip) :
    liftX T (Strip.chi T w) = w + level T := by rw [liftX,logParam_chi hT hw]

namespace Welded
variable (g : Welded L T σ)
include g

theorem charts : WeldedCharts L (capacity L T σ) T (X L T σ) (U L T σ) := by
  let y : ℝ := π/2
  have hy : y ∈ Ioo (0:ℝ) π := ⟨by unfold y; linarith [pi_pos],by unfold y; linarith [pi_pos]⟩
  let shift := fun z : ℂ => z + (y:ℂ)*I + level T
  have hm (x : ℝ) : shift x ∈ slab T := by
    simp only [slab, closedFlat, mem_setOf_eq, shift, Complex.add_im, Complex.ofReal_im,
      Complex.mul_I_im, Complex.ofReal_re, level_im, mem_Icc]
    constructor <;> linarith [hy.1, hy.2, pi_pos]
  have hd (x : ℝ) : HasDerivAt (σ ∘ shift) (deriv σ (shift x)) (x:ℂ) := by
    have hs : HasDerivAt shift 1 (x:ℂ) :=
      ((hasDerivAt_id' _).add_const _).add_const _
    simpa only [mul_one] using!
      (g.analytic _ (hm x)).differentiableAt.hasDerivAt.comp (x:ℂ) hs
  have ht : Tendsto (fun x : ℝ => shift x) atBot (leftEnd T) := by
    apply tendsto_inf.mpr
    refine ⟨tendsto_comap_iff.mpr ?_, tendsto_principal.mpr (Eventually.of_forall hm)⟩
    simpa [Function.comp_def,shift] using! (tendsto_id : Tendsto (id : ℝ → ℝ) atBot atBot)
  refine WeldedCharts.of_strip (σ := σ ∘ shift) g.certificate g.angle g.X_zero g.U_zero
    g.X_continuous g.U_continuous (fun _ => g.X_analytic) (fun _ => g.U_analytic)
    (fun _ => g.X_regular) (fun _ => g.U_regular)
    (fun _ hz => g.X_reflect (ball_subset_away _ hz)) (fun _ => g.arc) hy
    (Eventually.of_forall fun x => (hd x).differentiableAt) ?_ ?_
  · exact (g.left.comp ht).congr' (Eventually.of_forall fun x => (hd x).deriv.symm)
  refine Eventually.of_forall fun x => ?_
  have h := delta_mem x (Ioo_subset_Icc_self hy)
  rw [X_eq _ _ (Strip.chi_mem_away g.angle h), liftX_chi g.angle h]
  rfl

theorem inside : DiskGeometry T (Fixed.β L).re (X L T σ) :=
  (g.charts.geometry g.certificate).1

theorem outside :
    ExteriorMap L (capacity L T σ) T (Fixed.β L).re (X L T σ) (U L T σ) :=
  (g.charts.geometry g.certificate).2

theorem common :
    Strip.CommonCoordinate T (Strip.delta (Fixed.u L) (Fixed.δ L)) (X L T σ)
      (image L (X L T σ)) := g.charts.common g.certificate

end Welded
end TetrationEnergy.Single.Maps

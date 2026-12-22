import TetrationEnergy.Single.Band.BandRegular

/-! Compatibility with the normalized inverse, the two marked points
and the seam germ. Reflection propagates by analytic continuation. -/

set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Band
open Complex Set Filter Topology Weld Warp Fixed
open scoped Real ComplexConjugate

namespace Data
variable {L c T A : ℝ} {u : Cb} {z : ℂ} (d : Data L u c T A)
include d

theorem compatible : Maps.Compatible L T (χ L u c) (extended L u c) :=
  Maps.compatible_of_extension d.p.vert d.p.edges (fun _ hz => extended_base L hz.1)

theorem pole : extended L u c (π*I) = π*I := by
  have hm : point 0 π ∈ closedFlat (θ L) (2*π) := by
    rw [point_closedFlat]
    constructor <;> linarith only [d.cert.theta.2,Real.pi_gt_three]
  have hs : χ L u c (point 0 π) ∈ Maps.slab T := by
    rw [d.p.normalize,Maps.slab,point_closedFlat]
    constructor <;> linarith only [d.T_range.1,d.T_range.2]
  have he := d.compatible _ hm hs
  rw [d.p.normalize] at he
  simpa [point] using he

theorem marked :
    extended L u c (((π+2*T:ℝ):ℂ)*I) = ((π+2*θ L:ℝ):ℂ)*I := by
  have hm : point 0 (π+2*θ L) ∈ closedFlat (θ L) (2*π) := by
    rw [point_closedFlat]
    constructor <;> linarith only [d.cert.theta.1,d.cert.theta.2,Real.pi_gt_three]
  have hs : χ L u c (point 0 (π+2*θ L)) ∈ Maps.slab T := by
    rw [d.center,Maps.slab,point_closedFlat]
    constructor <;> linarith only [d.T_range.1,d.T_range.2]
  have he := d.compatible _ hm hs
  rw [d.center] at he
  simpa [point] using he

theorem seam : Maps.SeamGerm L T (extended L u c) := by
  apply Maps.SeamGerm.of_inverse d.cert d.compatible
    (d.p.vert.chi_continuous d.p.edges) _ d.p.seam
  rw [d.p.path_eq]
  change (head u c 0).im ∈ Ioo (T+π) (T+2*π)
  have hh := head_gap d.p 0
  rw [gap,show (head u c 0).re = 0 by simp [head,path]] at hh
  constructor <;> linarith only [hh,d.height,d.upper_height,Real.pi_gt_three]

theorem reflect (hz : z ∈ larger T) :
    extended L u c (-conj z) = -conj (extended L u c z) := by
  let f : ℂ → ℂ := fun w => -conj (extended L u c (-conj w))
  have hf : AnalyticOnNhd ℂ f (larger T) := by
    apply DifferentiableOn.analyticOnNhd _ (flat_open _ _)
    intro w hw
    have hm : -conj w ∈ larger T := by
      simpa only [larger,flat,mem_setOf_eq,neg_im,conj_im,neg_neg] using hw
    have hd : DifferentiableAt ℂ (fun v => extended L u c (-v)) (conj w) :=
      (d.regular hm).1.comp (conj w) differentiableAt_id.neg
    exact (differentiableAt_conj_conj_iff.mpr hd).neg.differentiableWithinAt
  have hm : point 0 T ∈ larger T := by
    rw [larger,point_flat]
    constructor <;> linarith only [Real.pi_pos]
  have hg : gap u c (point 0 T) ∈ Ioo 0 (2*π) := by
    simp only [gap,point_im,point_re,mem_Ioo]
    constructor <;> linarith only [d.height,d.upper_height,Real.pi_gt_three]
  have he : f =ᶠ[𝓝 (point 0 T)] extended L u c := by
    filter_upwards [(gap_cont d.p).continuousAt.eventually (isOpen_Ioo.eventually_mem hg)]
      with w hw
    have hb := mem_base.mpr (Ioo_subset_Icc_self hw)
    have hr : -conj w ∈ base u c := by rw [mem_base,gap_reflect d.cert d.p];exact mem_base.mp hb
    simp only [f,extended_base L hr,extended_base L hb,base_reflect d.cert d.p,map_neg,
      starRingEnd_self_apply,neg_neg]
  have hi := hf.eqOn_of_preconnected_of_eventuallyEq d.analytic
    (flat_convex _ _).isPreconnected hm he hz
  simpa only [f,map_neg,starRingEnd_self_apply,neg_neg] using congrArg (fun v : ℂ => -conj v) hi

end Data
end TetrationEnergy.Single.Band

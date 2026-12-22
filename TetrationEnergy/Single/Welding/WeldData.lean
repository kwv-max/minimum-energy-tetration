import TetrationEnergy.Single.Welding.WeldMeasure
import TetrationEnergy.Single.Axis.AxisBounds

/-! Derivation of all four scalar integral identities from the
normalization, the seam, and the inverse at the second central point. -/
noncomputable section
namespace TetrationEnergy.Single.Weld
open Set Fixed Warp Complex MeasureTheory
open scoped Real ComplexConjugate

variable {L c y x : ℝ} {u : Cb}

namespace Outside
variable (p : Outside L u c) (h : Certificate L)
include p h

theorem center_spec :
    π ∈ Ioo (tau u c 0) (upper (tau u c) 0) ∧ vertical (Φ L u c) 0 π = π := by
  have hh := p.vert.chi_spec p.edges.covers (pi_flat h)
  change χ L u c (point 0 π) ∈ band _ _ ∧ Φ L u c (χ L u c (point 0 π)) = _ at hh
  rw [p.normalize] at hh
  exact ⟨by simpa only [band,mem_setOf_eq,point_re,point_im] using hh.1,
    by rw [vertical,hh.2,point_im]⟩

theorem span_spec :
    π+2*spanT L u c ∈ Ioo (tau u c 0) (upper (tau u c) 0) ∧
      vertical (Φ L u c) 0 (π+2*spanT L u c) = π+2*θ L := by
  have hh := p.vert.chi_spec p.edges.covers (span_flat h)
  change χ L u c (point 0 _) ∈ band _ _ ∧ Φ L u c (χ L u c (point 0 _)) = _ at hh
  rw [p.span_point h] at hh
  exact ⟨by simpa only [band,mem_setOf_eq,point_re,point_im] using hh.1,
    by rw [vertical,hh.2,point_im]⟩

theorem span_pos : 0 < spanT L u c := by
  obtain ⟨ha,ea⟩ := p.center_spec h
  obtain ⟨hb,eb⟩ := p.span_spec h
  have hh := (p.vert.vertical_mono 0).lt_iff_lt (Ioo_subset_Icc_self ha) (Ioo_subset_Icc_self hb)
  rw [ea,eb] at hh
  linarith only [hh.mp (by linarith only [h.theta_mem.1])]

theorem axial_integral (x y : ℝ) :
    (∫ t in x..y, Real.exp (-axial L u t)) =
    vertical (Φ L u c) 0 (c-x) - vertical (Φ L u c) 0 (c-y) := by
  have hc : Continuous (fun t => Real.exp (-axial L u t)) :=
    Real.continuous_exp.comp (axial_cont h p.solved).neg
  have hi := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hc.intervalIntegrable 0 x) (hc.intervalIntegrable x y)
  rw [p.vertical_formula h,p.vertical_formula h]
  change (∫ t in (0:ℝ)..x, Real.exp (-axial L u t)) +
    (∫ t in x..y, Real.exp (-axial L u t)) =
      ∫ t in (0:ℝ)..y, Real.exp (-axial L u t) at hi
  linarith only [hi]

theorem data : Axis.Data L (axial L u) (tau u c 0) (spanT L u c) (d₀ L u c)
    (kappa L u c) (midS L u c) := by
  obtain ⟨ha,ea⟩ := p.center_spec h
  obtain ⟨hb,eb⟩ := p.span_spec h
  have ht := p.span_pos h
  have hl := (p.edges 0).1
  have hr := (p.edges 0).2
  have hh := p.tau_zero
  rw [p.upper_zero] at ha hb hr
  have hm : c-(π+tau u c 0) = π := by linarith only [hh]
  refine ⟨?_,?_,?_,?_,?_,?_,p.peak h,rfl⟩
  · constructor <;> linarith only [ha.1,ha.2,hh]
  · constructor <;> linarith only [hb.2,ht,hh]
  · rw [p.axial_integral h,sub_zero,hm,hr,ea]; ring
  · rw [p.axial_integral h,hm,← hh,ea,hl]
  · rw [p.axial_integral h,hm,sub_sub_eq_add_sub,add_sub_right_comm,hm,ea,eb];ring
  · rw [p.axial_integral h,hm,sub_sub_eq_add_sub,add_sub_right_comm,hm,ea,midS]

end Outside

theorem Outside.axis_two (p : Outside (Real.log 2) u c) :
    Axis.Bounds (tau u c 0) (spanT (Real.log 2) u c) (d₀ (Real.log 2) u c)
      (kappa (Real.log 2) u c) (midS (Real.log 2) u c)
      0.569 0.659 1.294 1.319 1.208 1.226 1.948 (-2.083) (-2.055) :=
  Axis.bounds_two (profile_two p.solved) (p.data Fixed.two)

theorem Outside.axis_e (p : Outside 1 u c) :
    Axis.Bounds (tau u c 0) (spanT 1 u c) (d₀ 1 u c)
      (kappa 1 u c) (midS 1 u c)
      0.706 0.792 1.649 1.713 1.280 1.305 1.711 (-1.873) (-1.804) :=
  Axis.bounds_e (profile_e p.solved) (p.data Fixed.e)

end TetrationEnergy.Single.Weld

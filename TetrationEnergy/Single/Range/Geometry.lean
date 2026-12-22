import TetrationEnergy.Single.Range.RowTests
import TetrationEnergy.Single.Range.Shape
import TetrationEnergy.Single.Range.Atlas

/-! The angular bounds provide the shape and contour simultaneously
for every exterior solution at the given logarithmic base. -/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.RangeProof
open Set Real Fixed Weld
variable {L c : ℝ} {u : Cb} {p : Row}

def Geometry (L : ℝ) (u : Cb) (c : ℝ) : Prop :=
  Orbit.Shape L (spanT L u c) (Band.extended L u c) ∧
  ContourResult L (spanT L u c) (kappa L u c) (Band.extended L u c) ∧
  Endpoints L (kappa L u c)

private theorem data_of_bounds (v : Row.OK p) (h : Certificate L)
    (ht : θ L ∈ Icc p.t p.T) (o : Outside L u c)
    (hs : Slant p.A u)
    (hb : StripBounds L u c p.low p.high p.B p.A 1.14 1.40 p.M (2*p.r) (6*p.s))
    (hh : tau u c 0 ∈ Ioo p.hL p.hU)
    (hw : spanT L u c ∈ Ioo p.TL p.TU) :
    Band.Data L u c (spanT L u c) p.A := by
  refine ⟨h,o,o.span_point h,?_,v.axis.slant,?_,?_,?_,?_,?_,hs,?_⟩
  · constructor <;> linarith only [v.clearance.span_lo,v.clearance.span_hi,hw.1,hw.2,pi_gt_three]
  · linarith only [v.core.core,hh.2,hw.1]
  · linarith only [v.core.height,hh.2,hw.1]
  · linarith only [v.core.top,hh.1,hw.2]
  · linarith only [v.core.above,hh.1,hw.2,ht.1]
  · linarith only [v.core.below,hh.2,hw.1,Box.pi.hi]
  · intro w hz
    exact ⟨(hb.deriv_range _ hz).1,(hb.deriv_range _ hz).2,hb.slant _ hz⟩

theorem geometry_of_row (v : Row.OK p) (h : Certificate L)
    (ht : θ L ∈ Icc p.t p.T) (o : Outside L u c) : Geometry L u c := by
  obtain ⟨a,b,ha,hb,hp⟩ := v.endpoints
  have hi := hp.inputs ha hb h ht
  obtain ⟨hm,hy⟩ := hp.coordinates ha hb h ht
  obtain ⟨hs,hs',hstrip,hpole⟩ := v.strip.run hi ht o
  obtain ⟨haxis,hvalid⟩ := v.axis.run hi ht o.solved hs hs'
  have data := o.data h
  have hh : tau u c 0 ∈ Ioo p.hL p.hU := data.height_bounds haxis hvalid
  have hw : spanT L u c ∈ Ioo p.TL p.TU := data.span_bounds haxis hvalid
  have hd : p.dL ≤ d₀ L u c := (data.derivative_bounds haxis hvalid).1
  have d := data_of_bounds v h ht o hs hstrip hh hw
  obtain ⟨hl,hu⟩ := data.midpoint_bounds haxis hvalid
  have hshape : Orbit.Shape L (spanT L u c) (Band.extended L u c) := by
    apply shape_of_middle d
    · change midS L u c - 2*π < -1.77
      linarith only [hu,h.theta.2,Box.pi.lo]
    change -2.43 ≤ midS L u c - 2*π - p.A*5.5
    change 2*θ L*p.floor ≤ (midS L u c-π)*(p.floor+p.dU) at hl
    have hd' : 3.1415926536 - 2.43 + p.A*5.5 ≤ midS L u c - π :=
      le_of_mul_le_mul_right (v.core.middle.trans ((mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left ht.1 (by norm_num : (0:ℝ) ≤ 2)) v.core.floor_pos.le).trans hl))
          v.core.sum_pos
    linarith only [hd',Box.pi.hi]

  obtain ⟨C,μ,hsigned,he⟩ := v.clearance.run h hm hy (Ioo_subset_Icc_self hw) hd
  refine ⟨hshape,?_,he⟩
  apply o.contour_of_axis hshape.toOrdered d.compatible _ rfl _ hpole hsigned
  · constructor <;> linarith only [hh.1,hh.2,hw.1,hw.2,o.tau_zero,pi_gt_three,
      v.clearance.span_lo,v.clearance.span_hi,v.axis.height.1,v.axis.height.2.2]
  have hsin := sin_pos_of_pos_of_lt_pi d.T_range.1 d.T_range.2
  rw [lt_div_iff₀ hsin,one_mul]
  exact (sin_le_one _).trans_lt (h.Y_range.1.trans_le (le_mul_of_one_le_right
    (zero_lt_one.trans h.Y_range.1).le ((show (1:ℝ) ≤ 1.18 by norm_num).trans
      (v.clearance.slope.trans hd))))

end TetrationEnergy.Single.RangeProof

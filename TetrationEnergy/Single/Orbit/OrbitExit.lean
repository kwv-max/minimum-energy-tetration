import TetrationEnergy.Single.Orbit.OrbitGeometry

/-! On leaving the overlap upwards a trajectory cannot re-enter the
union.  This is needed because the formal continuation itself is defined
on a larger open set than the two chart images. -/

set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Orbit
open Set Complex Fixed Warp Filter Topology
open scoped Real

variable {L T : ℝ} {σ : ℂ → ℂ} {z v w : ℂ}

def excess (σ : ℂ → ℂ) (T : ℝ) (z : ℂ) := z.im - profile σ z.re T

def rim (σ : ℂ → ℂ) (T t : ℝ) := point t (profile σ t (T+2*π) - 2*π)

@[simp] theorem rim_re (σ : ℂ → ℂ) (T t : ℝ) : (rim σ T t).re = t := point_re _ _
@[simp] theorem rim_im (σ : ℂ → ℂ) (T t : ℝ) :
    (rim σ T t).im = profile σ t (T+2*π) - 2*π := point_im _ _

theorem excess_neg (hz : z ∈ regionU σ T) : excess σ T z < 0 := sub_neg.mpr hz.2

namespace Shape
variable (s : Shape L T σ)
include s

/-- At the top edge the seam equation follows from its interior version
by continuity.  The point lies in the *other* open chart. -/
theorem seam_top (hv : v.im = T+2*π) :
    advance L (down (σ v)) = σ (down v) := by
  have h₁ : v ∈ closedFlat (T+π) (T+2*π) := by
    rw [closedFlat,mem_setOf,hv]
    exact right_mem_Icc.mpr (by linarith [Real.pi_pos])
  have h₂ : down v ∈ Maps.slab T := by
    rw [Maps.slab,closedFlat,mem_setOf,down_im,hv]
    constructor <;> linarith [Real.pi_pos]
  have h₃ := s.U_zone (s.subY (s.X_in_Y hv))
  have hc : Continuous down := continuous_id.sub continuous_const
  have hx : ContinuousAt (down ∘ σ) v :=
    hc.continuousAt.comp (s.analytic v (Maps.slabX h₁)).continuousAt
  have ha₀ : ContinuousAt (advance L) ((down ∘ σ) v) :=
    (advance_deriv s.certificate h₃).hasDerivAt.continuousAt
  have ha := ha₀.comp hx
  have hb : ContinuousAt (fun u => σ (down u)) v :=
    (s.analytic _ h₂).continuousAt.comp hc.continuousAt
  obtain ⟨f,hf,ht⟩ := mem_closure_iff_seq_limit.mp
    (closedFlat_subset_closure (by linarith [Real.pi_pos] : T+π < T+2*π) h₁)
  exact tendsto_nhds_unique ((ha.tendsto.comp ht).congr'
    (Eventually.of_forall fun n => s.step_eq (f n) (hf n))) (hb.tendsto.comp ht)

theorem rim_image (t : ℝ) : excess σ T (advance L (rim σ T t)) = 0 := by
  let v := source σ t (T+2*π)
  have hv : v.im = T+2*π := point_im _ _
  have hh : down (σ v) = rim σ T t := by
    rw [show σ v = _ from s.horizontal.source_spec t (h₂ T)]
    apply Complex.ext <;> simp
  have hu : (down v).im = T := by rw [down_im,hv]; ring
  have hm : down v ∈ Maps.slab T := by
    rw [Maps.slab,closedFlat,mem_setOf,hu]
    exact Ioo_subset_Icc_self (h₀ T)
  have hp := s.horizontal.profile_recover hm
  rw [hu] at hp
  rw [← hh,s.seam_top hv,excess,hp,sub_self]

theorem advance_excess (hz : z ∈ zone) (hi : z.im ≤ 0) :
    excess σ T z + 0.5 < excess σ T (advance L z) := by
  have ht := (abs_le.mp (s.ceiling_le (advance L z).re z.re)).2
  unfold excess
  linarith only [ht,advance_rise s.certificate hz hi,real_change s.certificate hz]

theorem advance_excess_end (ht : 3 ≤ |z.re|) :
    excess σ T z + 0.92 < excess σ T (advance L z) ∧
      excess σ T (advance L z) < excess σ T z + 1.5 := by
  obtain ⟨hl,hu,hr⟩ := advance_end s.certificate ht
  obtain ⟨ha,hb⟩ := abs_le.mp (s.ceiling_le (advance L z).re z.re)
  unfold excess
  constructor <;> linarith only [hl,hu,hr,ha,hb]

theorem advance_vertical_excess (ht : 3 ≤ |z.re|) (he : z.re = w.re) (hi : w.im ≤ z.im) :
    excess σ T (advance L w) ≤ excess σ T (advance L z) := by
  have hh := end_vertical_bound s.certificate ht he
  have hn : ‖z-w‖ = z.im-w.im := by
    rw [← abs_im_eq_norm.mpr (by rw [sub_re,he,sub_self] : (z-w).re = 0),sub_im,
      abs_of_nonneg (sub_nonneg.mpr hi)]
  rw [hn] at hh
  have hr := (abs_re_le_norm _).trans hh
  have hm := (abs_im_le_norm _).trans hh
  simp only [sub_re,he,sub_sub_sub_cancel_right] at hr
  simp only [sub_im] at hm
  have hx := (abs_le.mp (s.ceiling_le (advance L z).re (advance L w).re)).2
  simp only [excess,advance_im,advance_re] at hx ⊢
  linarith only [hr,(abs_le.mp hm).1,hx,hi]

theorem exit (hz : z ∈ regionU σ T) (hi : z.im < 0) (hx : z ∉ regionX σ T) :
    0 ≤ excess σ T (advance L z) := by
  have hb : (rim σ T z.re).im ≤ z.im :=
    le_of_not_gt fun h => hx ⟨hz.1,by rw [rim_im] at h; exact h⟩
  have ht : 5.5 < |z.re| := by
    by_contra! hr
    rw [rim_im] at hb
    exact ((s.center_band z.re hr).2.1.trans_le hb).not_ge hi.le
  exact (s.rim_image z.re) ▸
    s.advance_vertical_excess (by linarith : 3 ≤ |z.re|) (rim_re _ _ _).symm hb

theorem no_return (p : Route L z w) (hz : 0 ≤ excess σ T z) :
    0 ≤ excess σ T w := by
  induction p with
  | refl => exact hz
  | step hm hi _ ih =>
    apply ih
    linarith only [hz,s.advance_excess (basin_zone s.certificate hm) hi.le]

/-- Every nontrivial step joining two points of the union has to start
in the X chart. Reapplying this along the route keeps the whole path in U. -/
theorem must_X (hz : z ∈ regionU σ T) (hi : z.im < 0)
    (p : Route L (advance L z) w) (hw : w ∈ regionU σ T) : z ∈ regionX σ T := by
  by_contra hx
  exact (excess_neg hw).not_ge (s.no_return p (s.exit hz hi hx))

end Shape
end TetrationEnergy.Single.Orbit

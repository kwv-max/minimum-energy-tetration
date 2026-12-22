import TetrationEnergy.Single.Orbit.OrbitLift
import TetrationEnergy.Single.Geometry.MapsImage

/-!
# Geometry needed for the orbit construction

All hypotheses here concern the **first** strip and its three-sheet
extension.  The seam equation is deduced from its germ in physical coordinates.
Neither the orbit covering nor estimates on iterates are inputs.
-/

set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Orbit
open Set Complex Fixed Warp Filter Topology
open scoped Real

variable {L T r t y : ℝ} {σ : ℂ → ℂ} {z v : ℂ}

/-- The common lower envelope in the two cases of §5. -/
def floorHeight (t : ℝ) := -2.43 - 0.13 * max 0 (|t|-5)

theorem floorHeight_of_estimate
    (hs : -2.10 - 0.062*|t| ≤ y ∨ -1.85 - 0.097*|t| ≤ y) :
    floorHeight t ≤ y := by
  unfold floorHeight
  rcases le_total |t| 5 with h|h
  · rw [max_eq_left (by linarith : |t|-5 ≤ 0)]
    rcases hs with hs|hs <;> linarith
  · rw [max_eq_right (by linarith : 0 ≤ |t|-5)]
    rcases hs with hs|hs <;> linarith

def Inclined (d : ℂ) : Prop := |d.im| ≤ 0.13 * d.re

structure Shape (L T : ℝ) (σ : ℂ → ℂ) : Prop extends Maps.Welded L T σ where
  center_band : ∀ t, |t| ≤ 5.5 → profile σ t (T-π) < 0 ∧
    0 < profile σ t (T+2*π) - 2*π ∧ θ L < profile σ t T
  center_floor : ∀ t, |t| ≤ 5.5 → floorHeight t ≤ profile σ t (T+π) - 2*π
  ceiling : ∀ t, profile σ t T < 1.732*θ L
  angle_zero : ∀ t, |t| ≤ 5.5 → Inclined (deriv σ (source σ t T))
  far : ∀ t, 5.5 < |t| → ∀ y ∈ Ioo (T-π) (T+2*π),
    ((deriv σ (source σ t y))⁻¹).re ∈ Icc 1.07 1.48 ∧ Inclined (deriv σ (source σ t y))

theorem h₀ (T : ℝ) : T ∈ Ioo (T-π) (T+2*π) := by constructor <;> linarith [Real.pi_pos]
theorem h₁ (T : ℝ) : T+π ∈ Ioo (T-π) (T+2*π) := by constructor <;> linarith [Real.pi_pos]
theorem h₂ (T : ℝ) : T+2*π ∈ Icc (T-π) (T+2*π) :=
  right_mem_Icc.mpr (by linarith [Real.pi_pos])
theorem hneg (T : ℝ) : T-π ∈ Icc (T-π) (T+2*π) := left_mem_Icc.mpr (h₂ T).1

namespace Shape
variable (s : Shape L T σ)
include s

theorem openX : IsOpen (regionX σ T) :=
  band_open ((s.horizontal.graph_continuous (Ioo_subset_Icc_self (h₁ T))).sub continuous_const)
    ((s.horizontal.graph_continuous (h₂ T)).sub continuous_const)

theorem openY : IsOpen (regionY σ T) :=
  band_open (s.horizontal.graph_continuous (hneg T))
    (s.horizontal.graph_continuous (Ioo_subset_Icc_self (h₀ T)))

theorem openU : IsOpen (regionU σ T) := by
  rw [← region_union s.order]
  exact s.openX.union s.openY

theorem profile_le {S : Set ℝ} (hc : Convex ℝ S) (hr : r ∈ S) (ht : t ∈ S)
    (hy : y ∈ Ioo (T-π) (T+2*π))
    (hd : ∀ x ∈ S, Inclined (deriv σ (source σ x y))) :
    |profile σ r y - profile σ t y| ≤ 0.13 * |r-t| := by
  simp only [← Real.norm_eq_abs]
  let d := fun x => deriv σ (source σ x y)
  refine hc.norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun x => profile σ x y)
    (f' := fun x => (d x).im / (d x).re) ?_ ?_ ht hr
  · exact fun x _ => (s.horizontal.profile_slope x hy).hasDerivAt.hasDerivWithinAt
  · intro x hx
    have hp : 0 < (d x).re := s.positive _ (point_closedFlat.mpr (Ioo_subset_Icc_self hy))
    rw [Real.norm_eq_abs,abs_div,abs_of_pos hp,div_le_iff₀ hp]
    exact hd _ hx

theorem ceiling_le (r t : ℝ) :
    |profile σ r T - profile σ t T| ≤ 0.13 * |r-t| := by
  refine s.profile_le convex_univ (mem_univ _) (mem_univ _) (h₀ T) ?_
  intro x _
  rcases le_or_gt |x| 5.5 with h|h
  · exact s.angle_zero x h
  exact (s.far x h T (h₀ T)).2

theorem tail_profile_le (hy : y ∈ Ioo (T-π) (T+2*π)) (hr : 5.5 < r) :
    |profile σ r y - profile σ 5.5 y| ≤ 0.13 * (r-5.5) := by
  have hd : ContinuousOn (fun x => profile σ x y) (Icc 5.5 r) :=
    (s.horizontal.graph_continuous (Ioo_subset_Icc_self hy)).continuousOn
  let d := fun x => deriv σ (source σ x y)
  obtain ⟨x,hx,he⟩ := exists_hasDerivAt_eq_slope (fun x => profile σ x y)
    (fun x => (d x).im / (d x).re) hr hd
    (fun x _ => (s.horizontal.profile_slope x hy).hasDerivAt)
  have hi : |(d x).im / (d x).re| ≤ 0.13 := by
    have hp : 0 < (d x).re := s.positive _ (point_closedFlat.mpr (Ioo_subset_Icc_self hy))
    rw [abs_div,abs_of_pos hp,div_le_iff₀ hp]
    exact (s.far x (hx.1.trans_le (le_abs_self _)) _ hy).2
  rwa [he,abs_div,abs_of_pos (sub_pos.mpr hr),div_le_iff₀ (sub_pos.mpr hr)] at hi

theorem floor_bound (t : ℝ) : floorHeight t ≤ profile σ t (T+π) - 2*π := by
  rcases le_or_gt |t| 5.5 with ht|ht
  · exact s.center_floor t ht
  have hi := (abs_le.mp (s.tail_profile_le (h₁ T) ht)).1
  have he : profile σ |t| (T+π) = profile σ t (T+π) := by
    rcases le_total 0 t with h|h
    · rw [abs_of_nonneg h]
    rw [abs_of_nonpos h,s.horizontal.profile_even s.reflect _ (Ioo_subset_Icc_self (h₁ T))]
  rw [he] at hi
  have hb := s.center_floor 5.5 (by norm_num)
  norm_num [floorHeight] at hb
  rw [floorHeight,max_eq_right (by linarith : 0 ≤ |t|-5)]
  linarith only [hi,hb]

theorem U_zone (hz : z ∈ regionU σ T) : z ∈ zone := by
  rcases lt_or_ge 4.4 |z.re| with hr|hr
  · exact Or.inr hr
  have hb := (s.floor_bound z.re).trans_lt hz.1
  rw [floorHeight,max_eq_left (by linarith : |z.re|-5 ≤ 0)] at hb
  left
  exact abs_lt.mpr ⟨by linarith,by linarith only [hz.2,s.ceiling z.re,s.certificate.theta.2]⟩

theorem U_basin (hz : z ∈ regionU σ T) (hi : z.im < θ L) : z ∈ basin L := by
  have hb := (s.floor_bound z.re).trans_lt hz.1
  rw [floorHeight] at hb
  rcases le_total (|z.re|-5) 0 with hr|hr
  · rw [max_eq_left hr,mul_zero,sub_zero] at hb
    exact ⟨hi,Or.inl hb⟩
  · rw [max_eq_right hr] at hb
    exact ⟨hi,Or.inr hb⟩

theorem center_Y (hz : z ∈ core L) (hr : |z.re| ≤ 5.5) : z ∈ regionY σ T :=
  ⟨(s.center_band z.re hr).1.trans_le hz.1,hz.2.trans_lt (s.center_band z.re hr).2.2⟩

omit s in
theorem down_mem (hv : v ∈ flat (T+π) (T+2*π)) : down v ∈ flat (T-π) T := by
  rw [flat,mem_setOf,down_im]
  constructor <;> linarith only [hv.1,hv.2]

theorem step_physical (hv : v ∈ flat (T+π) (T+2*π)) :
    J₀ L (advance L (down (σ v))) = J₀ L (σ (down v)) := by
  have hm := s.U_zone (s.subX (s.horizontal.imageX.mapsTo hv))
  change down (σ v) ∈ zone at hm
  rw [s.identity (flat_subset _ _ (down_mem hv)),show down v + 2*π*I = v from
    sub_add_cancel ..,← Maps.J_down L (σ v),s.certificate.G_seam (zone_chart hm)]
  rfl

/-- The lift of the physical seam has no extra period. Near the unique
preimage of zero in X both lifts land in Y and hence coincide. -/
theorem step_eq (v : ℂ) (hv : v ∈ flat (T+π) (T+2*π)) :
    advance L (down (σ v)) = σ (down v) := by
  let A := advance L ∘ down ∘ σ
  let B := σ ∘ down
  have hd : AnalyticOnNhd ℂ down univ := fun _ _ => analyticAt_id.sub analyticAt_const
  have ha : AnalyticOnNhd ℂ A (flat (T+π) (T+2*π)) := by
    intro w hw
    have hm := s.U_zone (s.subX (s.horizontal.imageX.mapsTo hw))
    have hh : AnalyticAt ℂ (advance L) ((down ∘ σ) w) :=
      (s.certificate.G_analytic (zone_chart hm)).add analyticAt_const
    exact hh.comp ((hd (σ w) trivial).comp (s.analytic _ (Maps.slabX (flat_subset _ _ hw))))
  have hb : AnalyticOnNhd ℂ B (flat (T+π) (T+2*π)) :=
    fun w hw => (s.analytic (down w) (Maps.slabY (flat_subset _ _ (down_mem hw)))).comp
      (hd w trivial)
  obtain ⟨hl,ht,_⟩ := s.center_band 0 (by norm_num)
  have hz : (0:ℂ) ∈ regionX σ T := ⟨(s.order 0).first.trans hl,ht⟩
  obtain ⟨w,hw,hg⟩ := s.horizontal.imageX.surjOn hz
  have hy : A w ∈ regionY σ T := by
    have he : A w = point 0 (θ L) := by
      rw [show A w = advance L ((down ∘ σ) w) from rfl,hg,← ofReal_zero,advance_real s.certificate]
      simp [point]
    rw [he]
    exact s.center_Y (point_closedFlat.mpr (right_mem_Icc.mpr s.certificate.root.angle.1.le))
      (by norm_num)
  have he : A =ᶠ[𝓝 w] B := by
    filter_upwards [(ha _ hw).continuousAt.eventually (s.openY.eventually_mem hy),
      (flat_open _ _).eventually_mem hw] with r hr hr'
    exact s.J_inj (s.subY hr) (s.subY (s.horizontal.imageY.mapsTo (down_mem hr')))
      (s.step_physical hr')
  exact ha.eqOn_of_preconnected_of_eventuallyEq hb (flat_convex _ _).isPreconnected hw he hv

theorem advance_X : BijOn (advance L) (regionX σ T) (regionY σ T) := by
  refine ⟨?_,(advance_injective s.certificate).mono (fun _ hz => s.U_zone (s.subX hz)),?_⟩
  · intro u hu
    obtain ⟨v,hv,rfl⟩ := s.horizontal.imageX.surjOn hu
    rw [Function.comp_apply,s.step_eq v hv]
    apply s.horizontal.imageY.mapsTo
    rw [flat,mem_setOf,down_im]
    constructor <;> linarith only [hv.1,hv.2]
  · intro u hu
    obtain ⟨v,hv,rfl⟩ := s.horizontal.imageY.surjOn hu
    let w := v + 2*(π:ℂ)*I
    have hw : w ∈ flat (T+π) (T+2*π) := by
      simp [w,flat]
      constructor <;> linarith only [hv.1,hv.2]
    exact ⟨_,s.horizontal.imageX.mapsTo hw,(s.step_eq w hw).trans (by simp [down,w])⟩

/-- A bound on the *output* Y suffices to put every input X strictly
below θ. This avoids using a spurious full π-sized gap at the ends. -/
theorem X_below (hz : z ∈ regionX σ T) : z.im < θ L := by
  have h := s.certificate
  have hm := s.U_zone (s.subX hz)
  by_contra! he
  have ht := advance_above h hm (h.root.angle.1.le.trans he)
  have hu := (s.advance_X.mapsTo hz).2.trans (s.ceiling _)
  rw [advance_im] at ht hu
  have hh : |(G L z).im| < 0.732*θ L := abs_lt.mpr
    ⟨by linarith only [ht,h.theta.1],by linarith only [hu]⟩
  obtain ⟨v,hv,hg⟩ := h.G_covers hh.le
  have hm' : v ∈ zone := Or.inl (by linarith only [hv,h.theta.2])
  have he' : v = z := advance_injective h hm' hm (by rw [advance,advance,hg])
  subst v
  linarith only [h.G_vertical_lower hv,hh,he,le_abs_self z.im]

theorem X_basin (hz : z ∈ regionX σ T) : z ∈ basin L :=
  s.U_basin (s.subX hz) (s.X_below hz)

theorem high_Y (hz : z ∈ regionU σ T) (hi : θ L ≤ z.im) : z ∈ regionY σ T := by
  rw [← region_union s.order] at hz
  exact hz.resolve_left (fun hx => hi.not_gt (s.X_below hx))

end Shape
end TetrationEnergy.Single.Orbit

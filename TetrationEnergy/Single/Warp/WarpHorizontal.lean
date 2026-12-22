import TetrationEnergy.Single.Warp.WarpCore

/-! For a straight horizontal strip one may instead solve for the real
coordinate on each line. No constancy of the imaginary parts on the upper
or lower edges is required. -/

set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Warp
open Set Filter Topology
open scoped ComplexConjugate

def horizontal (σ : ℂ → ℂ) (y x : ℝ) := (σ (point x y)).re

structure Horizontal (l h : ℝ) (σ : ℂ → ℂ) : Prop where
  ordered : l < h
  continuous : ContinuousOn σ (closedFlat l h)
  diff : DifferentiableOn ℂ σ (flat l h)
  positive : ∀ z ∈ flat l h, 0 < (deriv σ z).re
  rows : ∀ y ∈ Icc l h, Function.Bijective (horizontal σ y)

/-- Horizontal inversion at prescribed real output r and source height y. -/
def abscissa (σ : ℂ → ℂ) (r y : ℝ) := Function.invFun (horizontal σ y) r

def source (σ : ℂ → ℂ) (r y : ℝ) := point (abscissa σ r y) y

/-- The graph height s(r,y) in §§4–5. -/
def profile (σ : ℂ → ℂ) (r y : ℝ) := (σ (source σ r y)).im

namespace Horizontal
variable {σ : ℂ → ℂ} {l h x y u r : ℝ} {z : ℂ}
variable (m : Horizontal l h σ)
include m

theorem strict_deriv (hz : z ∈ flat l h) :
    HasStrictDerivAt σ (deriv σ z) z :=
  (m.diff.analyticOnNhd (flat_open l h) z hz).hasStrictDerivAt

theorem row_deriv (hy : y ∈ Ioo l h) (x : ℝ) :
    HasStrictDerivAt (horizontal σ y) (deriv σ (point x y)).re x :=
  horizontal_re (m.strict_deriv (point_flat.mpr hy))

theorem row_mono_open (hy : y ∈ Ioo l h) : StrictMono (horizontal σ y) := by
  apply strictMono_of_deriv_pos
  intro x
  rw [(m.row_deriv hy x).hasDerivAt.deriv]
  exact m.positive _ (point_flat.mpr hy)

theorem row_cont (x : ℝ) : ContinuousOn (fun y => horizontal σ y x) (Icc l h) :=
  Complex.continuous_re.comp_continuousOn (m.continuous.comp
    (point_continuous x).continuousOn fun _ hy => point_closedFlat.mpr hy)

/-- Strict monotonicity at either boundary follows by continuity and row injectivity. -/
theorem row_mono (hy : y ∈ Icc l h) : StrictMono (horizontal σ y) := by
  intro x x' hx
  apply lt_of_le_of_ne _ ((m.rows y hy).1.ne hx.ne)
  have hy' : y ∈ closure (Ioo l h) := by rwa [closure_Ioo m.ordered.ne]
  obtain ⟨v,hv,ht⟩ := mem_closure_iff_seq_limit.mp hy'
  have hc (w : ℝ) := (m.row_cont w y hy).tendsto.comp (tendsto_nhdsWithin_iff.mpr
    ⟨ht,Eventually.of_forall fun i => Ioo_subset_Icc_self (hv i)⟩)
  exact le_of_tendsto_of_tendsto' (hc x) (hc x') (fun i => (m.row_mono_open (hv i) hx).le)

theorem abscissa_spec (r : ℝ) (hy : y ∈ Icc l h) :
    horizontal σ y (abscissa σ r y) = r :=
  Function.rightInverse_invFun (m.rows y hy).2 r

theorem source_spec (r : ℝ) (hy : y ∈ Icc l h) :
    σ (source σ r y) = point r (profile σ r y) := by
  apply Complex.ext
  · rw [point_re]
    exact m.abscissa_spec r hy
  · rw [point_im]
    rfl

theorem source_recover (hz : z ∈ closedFlat l h) :
    source σ (σ z).re z.im = z := by
  have hx : abscissa σ (σ z).re z.im = z.re := by
    apply (m.rows _ hz).1
    rw [m.abscissa_spec _ hz,horizontal,point_parts]
  rw [source,hx,point_parts]

theorem profile_recover (hz : z ∈ closedFlat l h) :
    profile σ (σ z).re z.im = (σ z).im := by
  rw [profile,m.source_recover hz]

theorem abscissa_continuous (r : ℝ) : ContinuousOn (abscissa σ r) (Icc l h) := by
  intro y hy
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let x := abscissa σ r y
  have hx : horizontal σ y x = r := m.abscissa_spec _ hy
  have h₁ : horizontal σ y (x-ε) < r :=
    (m.row_mono hy (sub_lt_self x hε)).trans_eq hx
  have h₂ : r < horizontal σ y (x+ε) :=
    hx.symm.trans_lt (m.row_mono hy (lt_add_of_pos_right x hε))
  filter_upwards [self_mem_nhdsWithin,(m.row_cont (x-ε) y hy).tendsto.eventually (gt_mem_nhds h₁),
    (m.row_cont (x+ε) y hy).tendsto.eventually (lt_mem_nhds h₂)] with v hv h₃ h₄
  have h₅ : x-ε < abscissa σ r v :=
    (m.row_mono hv).lt_iff_lt.mp (h₃.trans_eq (m.abscissa_spec _ hv).symm)
  have h₆ : abscissa σ r v < x+ε :=
    (m.row_mono hv).lt_iff_lt.mp ((m.abscissa_spec _ hv).trans_lt h₄)
  rw [Real.dist_eq,abs_lt]
  change -ε < abscissa σ r v - x ∧ abscissa σ r v - x < ε
  constructor <;> linarith

theorem profile_continuous (r : ℝ) : ContinuousOn (profile σ r) (Icc l h) := by
  have hc : ContinuousOn (source σ r) (Icc l h) := by
    unfold source point
    have := m.abscissa_continuous r
    fun_prop
  exact Complex.continuous_im.comp_continuousOn (m.continuous.comp hc
    fun _ hy => point_closedFlat.mpr hy)

theorem profile_derivative (r : ℝ) (hy : y ∈ Ioo l h) :
    HasStrictDerivAt (profile σ r) (speed (deriv σ (source σ r y))) y := by
  have hz : source σ r y ∈ flat l h := point_flat.mpr hy
  have hc := level_deriv (line := point r) (proj := Complex.im) (q := profile σ r)
    (m.strict_deriv hz) (m.positive _ hz) (m.source_spec r (Ioo_subset_Icc_self hy))
    (point_continuous r) (fun h => vertical_im h) (by
      filter_upwards [(flat_open l h).eventually_mem hz] with w hw
      intro u hh
      have e := m.profile_recover (flat_subset l h hw)
      rw [hh,point_im,point_re] at e
      exact e)
  simpa only [source,point_im] using hc

theorem profile_mono (r : ℝ) : StrictMonoOn (profile σ r) (Icc l h) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (m.profile_continuous r)
  rw [interior_Icc]
  intro y hy
  rw [(m.profile_derivative r hy).hasDerivAt.deriv]
  have hp := m.positive (source σ r y) (point_flat.mpr hy)
  exact hp.trans_le (speed_lower hp)

theorem injective : InjOn σ (closedFlat l h) := by
  intro z hz w hw he
  have hl := m.profile_recover hz
  rw [he] at hl
  have hy := (m.profile_mono (σ w).re).injOn hz hw (hl.trans (m.profile_recover hw).symm)
  calc
    z = source σ (σ z).re z.im := (m.source_recover hz).symm
    _ = w := by rw [he,hy,m.source_recover hw]

/-- The image of a closed strip is the region between its two edge profiles. -/
theorem bijective_closed :
    BijOn σ (closedFlat l h)
      (closedBand (fun r => profile σ r l) (fun r => profile σ r h)) := by
  have him (r : ℝ) := (m.profile_continuous r).image_Icc_of_monotoneOn m.ordered.le
    (m.profile_mono r).monotoneOn
  refine ⟨?_,m.injective,?_⟩
  · intro z hz
    change (σ z).im ∈ Icc (profile σ (σ z).re l) (profile σ (σ z).re h)
    rw [← him]
    exact ⟨z.im,hz,m.profile_recover hz⟩
  · intro w hw
    change w.im ∈ Icc (profile σ w.re l) (profile σ w.re h) at hw
    rw [← him] at hw
    obtain ⟨y,hy,he⟩ := hw
    exact ⟨source σ w.re y,point_closedFlat.mpr hy,by rw [m.source_spec _ hy,he,point_parts]⟩

theorem bijective_open :
    BijOn σ (flat l h) (band (fun r => profile σ r l) (fun r => profile σ r h)) := by
  have him (r : ℝ) := (m.profile_continuous r).image_Ioo_of_strictMonoOn m.ordered.le
    (m.profile_mono r)
  refine ⟨?_,m.injective.mono (flat_subset l h),?_⟩
  · intro z hz
    change (σ z).im ∈ Ioo (profile σ (σ z).re l) (profile σ (σ z).re h)
    rw [← him]
    exact ⟨z.im,hz,m.profile_recover (flat_subset l h hz)⟩
  · intro w hw
    change w.im ∈ Ioo (profile σ w.re l) (profile σ w.re h) at hw
    rw [← him] at hw
    obtain ⟨y,hy,he⟩ := hw
    exact ⟨source σ w.re y,point_flat.mpr hy,by
      rw [m.source_spec _ (Ioo_subset_Icc_self hy),he,point_parts]⟩

theorem restrict {l' h' : ℝ} (hl : l ≤ l') (hh : h' ≤ h) (ho : l' < h') :
    Horizontal l' h' σ := by
  have hu : flat l' h' ⊆ flat l h := fun _ hz => Ioo_subset_Ioo hl hh hz
  exact ⟨ho,m.continuous.mono (fun _ hz => Icc_subset_Icc hl hh hz),
    m.diff.mono hu,fun z hz => m.positive z (hu hz),fun y hy => m.rows y (Icc_subset_Icc hl hh hy)⟩

theorem graph_abscissa_continuous (hy : y ∈ Icc l h) :
    Continuous (fun r => abscissa σ r y) := by
  let e := (m.row_mono hy).orderIsoOfSurjective _ (m.rows y hy).2
  have he : (fun r => abscissa σ r y) = e.symm := by
    funext r
    apply e.injective
    rw [e.apply_symm_apply]
    exact m.abscissa_spec r hy
  rw [he]
  exact e.symm.continuous

theorem graph_continuous (hy : y ∈ Icc l h) : Continuous (fun r => profile σ r y) :=
  Complex.continuous_im.comp (m.continuous.comp_continuous
    ((point_continuous' y).comp (m.graph_abscissa_continuous hy)) fun _ => point_closedFlat.mpr hy)

theorem profile_even
    (hs : ∀ z ∈ closedFlat l h, σ (-conj z) = -conj (σ z)) (r : ℝ) (hy : y ∈ Icc l h) :
    profile σ (-r) y = profile σ r y := by
  have hz : source σ r y ∈ closedFlat l h := point_closedFlat.mpr hy
  have hw : -conj (source σ r y) ∈ closedFlat l h := by
    simpa only [closedFlat,mem_setOf_eq,Complex.neg_im,Complex.conj_im,neg_neg] using hz
  have he := m.profile_recover hw
  rw [hs _ hz,m.source_spec _ hy] at he
  simpa only [Complex.neg_re,Complex.neg_im,Complex.conj_re,Complex.conj_im,
    neg_neg,point_re,point_im,source] using he

/-- The derivative along an individual graph. At an edge this only needs
a strict derivative at the chosen point, not a uniform extension radius. -/
theorem profile_slope_of_deriv (hy : y ∈ Icc l h)
    {d : ℂ} (hd : HasStrictDerivAt σ d (source σ r y)) (hp : 0 < d.re) :
    HasStrictDerivAt (fun t => profile σ t y) (d.im / d.re) r := by
  have hr : HasStrictDerivAt (horizontal σ y) d.re (abscissa σ r y) := horizontal_re hd
  have hh : ∀ᶠ x in 𝓝 (abscissa σ r y), abscissa σ (horizontal σ y x) y = x :=
    Eventually.of_forall fun x => Function.leftInverse_invFun (m.rows y hy).1 x
  have h₁ := hr.to_local_left_inverse (g := fun t => abscissa σ t y) hp.ne' hh
  rw [m.abscissa_spec _ hy] at h₁
  rw [div_eq_mul_inv]
  exact (horizontal_im hd).comp_of_eq _ h₁ rfl

theorem profile_slope (r : ℝ) (hy : y ∈ Ioo l h) :
    HasStrictDerivAt (fun t => profile σ t y)
      ((deriv σ (source σ r y)).im / (deriv σ (source σ r y)).re) r :=
  m.profile_slope_of_deriv (Ioo_subset_Icc_self hy) (m.strict_deriv (point_flat.mpr hy))
    (m.positive _ (point_flat.mpr hy))

theorem profile_gap {A B v : ℝ} (r : ℝ) (ha : 0 < A)
    (hb : ∀ y ∈ Ioo l h, ((deriv σ (source σ r y))⁻¹).re ∈ Icc A B)
    (hu : u ∈ Icc l h) (hv : v ∈ Icc l h) (huv : u ≤ v) :
    (v-u)/B ≤ profile σ r v - profile σ r u ∧
      profile σ r v - profile σ r u ≤ (v-u)/A := by
  have hd : DifferentiableOn ℝ (profile σ r) (interior (Icc l h)) := by
    rw [interior_Icc]
    exact fun _ hy => (m.profile_derivative r hy).hasDerivAt.differentiableAt.differentiableWithinAt
  rw [div_eq_inv_mul,div_eq_inv_mul]
  constructor
  · refine (convex_Icc _ _).mul_sub_le_image_sub_of_le_deriv
      (m.profile_continuous r) hd ?_ _ hu _ hv huv
    rw [interior_Icc]
    intro y hy
    rw [(m.profile_derivative r hy).hasDerivAt.deriv,speed_inv]
    exact inv_anti₀ (ha.trans_le (hb y hy).1) (hb y hy).2
  · refine (convex_Icc _ _).image_sub_le_mul_sub_of_deriv_le
      (m.profile_continuous r) hd ?_ _ hu _ hv huv
    rw [interior_Icc]
    intro y hy
    rw [(m.profile_derivative r hy).hasDerivAt.deriv,speed_inv]
    exact inv_anti₀ ha (hb y hy).1

end Horizontal
end TetrationEnergy.Single.Warp

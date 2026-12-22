import TetrationEnergy.Single.Warp.WarpInverse
import TetrationEnergy.Single.Warp.WarpHorizontal

/-! The range assertion for g in §4. Uniform positivity is imposed only in
the open strip. The inverse is holomorphic near every point of the smaller
closed strip, including its two edges. -/

set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Warp
open Filter Set Topology
open scoped NNReal

variable {g : ℂ → ℂ} {b t : ℝ → ℝ} {l h a θ x y u : ℝ} {z w : ℂ}

namespace Vertical
variable (v : Vertical b t a g)
include v

theorem vertical_gap_strict (hd : ∀ w ∈ band b t, a < (deriv g w).re)
    (hy : y ∈ Icc (b x) (t x)) (hu : u ∈ Icc (b x) (t x)) (hyu : y < u) :
    a*(u-y) < vertical g x u - vertical g x y := by
  refine (convex_Icc _ _).mul_sub_lt_image_sub_of_lt_deriv
    (v.vertical_continuous x) ?_ ?_ _ hy _ hu hyu
  · rw [interior_Icc]
    exact fun _ hg => (v.vertical_deriv hg).differentiableAt.differentiableWithinAt
  · rw [interior_Icc]
    intro r hr
    rw [(v.vertical_deriv hr).deriv]
    exact hd _ (point_band.mpr hr)

/-- Local inverse derivative without restricting the image to a horizontal strip. -/
theorem chi_deriv_image (hi : InjOn g (closedBand b t)) (hw : w ∈ g '' band b t) :
    HasStrictDerivAt (chi g b t) (deriv g (chi g b t w))⁻¹ w := by
  obtain ⟨z,hz,rfl⟩ := hw
  have hl : ∀ᶠ u in 𝓝 z, chi g b t (g u) = u := by
    filter_upwards [(band_open v.bottom v.top).eventually_mem hz] with u hu
    exact hi.leftInvOn_invFunOn (band_subset b t hu)
  rw [hl.self_of_nhds]
  exact (v.strict_deriv hz).to_local_left_inverse (ne_of_re (v.deriv_pos hz)) hl

theorem chi_analytic_image (hi : InjOn g (closedBand b t)) :
    AnalyticOnNhd ℂ (chi g b t) (g '' band b t) := by
  have ho : IsOpen (g '' band b t) := by
    apply isOpen_iff_mem_nhds.mpr
    rintro _ ⟨z,hz,rfl⟩
    rw [← (v.strict_deriv hz).map_nhds_eq (ne_of_re (v.deriv_pos hz))]
    exact image_mem_map ((band_open v.bottom v.top).mem_nhds hz)
  exact DifferentiableOn.analyticOnNhd
    (fun _ hw => (v.chi_deriv_image hi hw).hasDerivAt.differentiableAt.differentiableWithinAt) ho

end Vertical

namespace Vertical
variable (v : Vertical (fun _ => l) (fun _ => h) a g)
include v

/-- Extend the lower slope bound to horizontal lines on the boundary. -/
theorem row_gap (hy : y ∈ Icc l h) (hxu : x ≤ u) :
    a*(u-x) ≤ horizontal g y u - horizontal g y x := by
  have h₀ (r : ℝ) : ContinuousOn (fun s => horizontal g s r) (Icc l h) :=
    Complex.continuous_re.comp_continuousOn (v.continuous.comp
      (point_continuous r).continuousOn fun _ hs => point_closedFlat.mpr hs)
  have ho : l < h := v.ordered 0
  have hy' : y ∈ closure (Ioo l h) := by rwa [closure_Ioo ho.ne]
  obtain ⟨f,hf,ht⟩ := mem_closure_iff_seq_limit.mp hy'
  have hc (r : ℝ) := (h₀ r y hy).tendsto.comp (tendsto_nhdsWithin_iff.mpr
    ⟨ht,Eventually.of_forall fun i => Ioo_subset_Icc_self (hf i)⟩)
  refine ge_of_tendsto' ((hc u).sub (hc x)) ?_
  intro i
  have hd (r : ℝ) : HasDerivAt (horizontal g (f i)) (deriv g (point r (f i))).re r :=
    (horizontal_re (v.strict_deriv (point_flat.mpr (hf i)))).hasDerivAt
  apply mul_sub_le_image_sub_of_le_deriv (fun r => (hd r).differentiableAt) _ hxu
  intro r
  rw [(hd r).deriv]
  exact v.lower _ (point_flat.mpr (hf i))

theorem horizontal_rows (hy : y ∈ Icc l h) :
    StrictMono (horizontal g y) ∧ Function.Surjective (horizontal g y) := by
  refine increasing_bijective v.positive ?_ (fun _ _ hxu => v.row_gap hy hxu)
  exact Complex.continuous_re.comp (v.continuous.comp_continuous (point_continuous' y)
    fun _ => point_closedFlat.mpr hy)

theorem toHorizontal : Horizontal l h g :=
  ⟨v.ordered 0,v.continuous,v.diff,fun _ hz => v.deriv_pos hz,
    fun _ hy => ⟨(v.horizontal_rows hy).1.injective,(v.horizontal_rows hy).2⟩⟩

end Vertical

/-- The inverse on the strip of half height θ. -/
def inverse (g : ℂ → ℂ) (θ : ℝ) := chi g (fun _ => -θ) (fun _ => θ)

structure RealStrip (g : ℂ → ℂ) (θ a : ℝ) : Prop where
  height : 0 < θ
  positive : 0 < a
  continuous : ContinuousOn g (closedFlat (-θ) θ)
  diff : DifferentiableOn ℂ g (flat (-θ) θ)
  lower : ∀ z ∈ flat (-θ) θ, a < (deriv g z).re
  real : ∀ x : ℝ, (g x).im = 0

namespace RealStrip
variable (m : RealStrip g θ a)
include m

theorem toVertical : Vertical (fun _ => -θ) (fun _ => θ) a g :=
  ⟨continuous_const,continuous_const,fun _ => neg_lt_self m.height,
    m.continuous,m.diff,m.positive,fun z hz => (m.lower z hz).le⟩

theorem injective : InjOn g (closedFlat (-θ) θ) := m.toVertical.toHorizontal.injective

theorem edges (x : ℝ) :
    vertical g x (-θ) < -(a*θ) ∧ a*θ < vertical g x θ := by
  have h₀ : vertical g x 0 = 0 := by simp [vertical,point,m.real]
  have hθ : -θ < θ := neg_lt_self m.height
  have hc : (0:ℝ) ∈ Icc (-θ) θ := ⟨neg_nonpos.mpr m.height.le,m.height.le⟩
  have h₁ := m.toVertical.vertical_gap_strict m.lower (x := x)
    (left_mem_Icc.mpr hθ.le) hc (neg_lt_zero.mpr m.height)
  have h₂ := m.toVertical.vertical_gap_strict m.lower (x := x)
    hc (right_mem_Icc.mpr hθ.le) m.height
  constructor <;> linarith

theorem covers : Covers g (fun _ => -θ) (fun _ => θ) (-(a*θ)) (a*θ) :=
  fun x => ⟨(m.edges x).1.le,(m.edges x).2.le⟩

/-- A closed target strip is contained in the image of the open source. -/
theorem range : closedFlat (-(a*θ)) (a*θ) ⊆ g '' flat (-θ) θ := by
  intro w hw
  obtain ⟨z,hz,he⟩ := m.toVertical.covers_closed m.covers
    (neg_lt_self (mul_pos m.positive m.height)) hw
  have hv : vertical g z.re z.im = w.im := by rw [vertical,point_parts,he]
  refine ⟨z,⟨lt_of_le_of_ne hz.1 ?_,lt_of_le_of_ne hz.2 ?_⟩,he⟩
  · intro hb
    change -θ = z.im at hb
    have h := (m.edges z.re).1
    rw [hb,hv] at h
    exact h.not_ge hw.1
  · intro ht
    change z.im = θ at ht
    rw [ht] at hv
    exact ((m.edges z.re).2.trans_eq hv).not_ge hw.2

theorem left_inverse (hz : z ∈ closedFlat (-θ) θ) : inverse g θ (g z) = z :=
  m.injective.leftInvOn_invFunOn hz

theorem inverse_spec (hw : w ∈ closedFlat (-(a*θ)) (a*θ)) :
    inverse g θ w ∈ flat (-θ) θ ∧ g (inverse g θ w) = w := by
  obtain ⟨z,hz,rfl⟩ := m.range hw
  rw [m.left_inverse (flat_subset _ _ hz)]
  exact ⟨hz,rfl⟩

theorem inverse_deriv (hw : w ∈ closedFlat (-(a*θ)) (a*θ)) :
    HasStrictDerivAt (inverse g θ) (deriv g (inverse g θ w))⁻¹ w :=
  m.toVertical.chi_deriv_image m.injective (m.range hw)

theorem inverse_analytic : AnalyticOnNhd ℂ (inverse g θ) (closedFlat (-(a*θ)) (a*θ)) :=
  fun _ hw => m.toVertical.chi_analytic_image m.injective _ (m.range hw)

theorem inverse_lipschitz :
    LipschitzOnWith (⟨a⁻¹,inv_nonneg.mpr m.positive.le⟩ : ℝ≥0)
      (inverse g θ) (closedFlat (-(a*θ)) (a*θ)) := by
  apply lipschitzOnWith_iff_dist_le_mul.mpr
  intro x hx y hy
  rw [dist_eq_norm,dist_eq_norm]
  have hc : Convex ℝ (closedFlat (-(a*θ)) (a*θ)) :=
    (convex_halfSpace_im_ge _).inter (convex_halfSpace_im_le _)
  refine hc.norm_image_sub_le_of_norm_deriv_le
    (fun _ hw => (m.inverse_deriv hw).hasDerivAt.differentiableAt) ?_ hy hx
  intro w hw
  rw [(m.inverse_deriv hw).hasDerivAt.deriv,norm_inv]
  exact inv_anti₀ m.positive ((m.lower _ (m.inverse_spec hw).1).le.trans (Complex.re_le_norm _))

end RealStrip
end TetrationEnergy.Single.Warp

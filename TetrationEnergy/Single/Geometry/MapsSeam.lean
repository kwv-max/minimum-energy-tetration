import TetrationEnergy.Single.Geometry.MapsExterior

/-!
# The seam identity on the lower strip

The two boundary equations for the normalized inverse imply equality on
a curve. The analytic identity theorem then identifies the second disk
chart with the exponential of the first, all the way to both open arcs.
-/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Maps
open Set Filter Topology Metric Real Warp
open Complex (I)
open scoped ComplexConjugate
variable {L T : ℝ} {σ χ : ℂ → ℂ} {v w : ℂ}

/-- Equality on any set with a finite accumulation point in the lower strip. -/
def SeamGerm (L T : ℝ) (σ : ℂ → ℂ) : Prop :=
  ∃ v ∈ closedFlat (T-π) T, ∃ᶠ z in 𝓝[≠] v,
    Fixed.J₀ L (σ z) = Complex.exp ((L:ℂ) * Fixed.J₀ L (σ (z + 2*π*I)))

/-- The seam may be parametrized on just a neighborhood of one point. -/
theorem SeamGerm.of_curve (hc : Fixed.Certificate L) {γ : ℝ → ℂ}
    (hm : γ 0 ∈ closedFlat (T-π) T) (hγ : ContinuousAt γ 0)
    (hg : ∀ᶠ t in 𝓝 (0:ℝ), σ (γ t) = point (Fixed.g L t) (Fixed.θ L) ∧
      σ (γ t + 2*π*I) = point t (2*π)) : SeamGerm L T σ := by
  have ht : Tendsto γ (𝓝[≠] 0) (𝓝[≠] (γ 0)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨hγ.continuousWithinAt.tendsto, ?_⟩
    filter_upwards [self_mem_nhdsWithin, hg.filter_mono nhdsWithin_le_nhds] with t ht ht'
    intro he
    change γ t = γ 0 at he
    have h := ht'.2
    rw [he, hg.self_of_nhds.2] at h
    exact ht (by simpa using (congrArg Complex.re h).symm : t = 0)
  refine ⟨γ 0,hm,ht.frequently (Eventually.frequently ?_)⟩
  filter_upwards [hg.filter_mono nhdsWithin_le_nhds] with t ht
  rw [ht.1, ht.2, show point t (2*π) = (t:ℂ) + 2*π*I by simp [point],
    J_up, hc.seam_identity]
  rfl

/-- Only where the original inverse lands on the three strips do we
need the extension to agree with the original primitive. -/
def Compatible (L T : ℝ) (χ σ : ℂ → ℂ) : Prop :=
  ∀ w ∈ closedFlat (Fixed.θ L) (2*π), χ w ∈ slab T → σ (χ w) = w

theorem compatible_of_extension {Φ : ℂ → ℂ} {τ : ℝ → ℝ} {c : ℝ}
    (hv : Vertical τ (upper τ) c Φ) (hf : FlatBoundary Φ τ (upper τ) (Fixed.θ L) (2*π))
    (he : EqOn σ Φ (closedBand τ (upper τ) ∩ slab T)) :
    Compatible L T (chi Φ τ (upper τ)) σ := by
  intro w hw hm
  obtain ⟨hb, h⟩ := hv.chi_closed_spec hf hw
  exact (he ⟨hb,hm⟩).trans h

theorem SeamGerm.of_inverse (hc : Fixed.Certificate L)
    (hi : Compatible L T χ σ) (hχ : ContinuousOn χ (closedFlat (Fixed.θ L) (2*π)))
    (hm : (χ (point 0 (2*π))).im ∈ Ioo (T+π) (T+2*π))
    (hseam : ∀ t, χ (point t (2*π)) = χ (point (Fixed.g L t) (Fixed.θ L)) + 2*π*I) :
    SeamGerm L T σ := by
  let γ := fun t => χ (point t (2*π)) - 2*π*I
  have hθ : Fixed.θ L ≤ 2*π := by linarith [hc.theta.2, Real.pi_gt_three]
  have ht (t : ℝ) : point t (2*π) ∈ closedFlat (Fixed.θ L) (2*π) :=
    point_closedFlat.mpr (right_mem_Icc.mpr hθ)
  have hb (t : ℝ) : point (Fixed.g L t) (Fixed.θ L) ∈ closedFlat (Fixed.θ L) (2*π) :=
    point_closedFlat.mpr (left_mem_Icc.mpr hθ)
  have hγ : Continuous γ := (hχ.comp_continuous (point_continuous' _) ht).sub continuous_const
  have h₀ : γ 0 ∈ flat (T-π) T := by
    simp only [γ, flat, mem_setOf_eq, Complex.sub_im, Complex.mul_I_im,
      Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, sub_zero, mem_Ioo]
    constructor <;> linarith [hm.1, hm.2]
  apply SeamGerm.of_curve hc (flat_subset _ _ h₀) hγ.continuousAt
  filter_upwards [hγ.continuousAt.eventually ((flat_open _ _).eventually_mem h₀)] with t ht'
  have hx : γ t + 2*π*I ∈ closedFlat (T+π) (T+2*π) := by
    simp only [closedFlat,mem_setOf_eq,Complex.add_im,Complex.mul_I_im,Complex.mul_re,
      Complex.re_ofNat,Complex.im_ofNat,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,mem_Icc]
    constructor <;> linarith [ht'.1, ht'.2]
  have hy := slabY (flat_subset _ _ ht')
  have he : γ t = χ (point (Fixed.g L t) (Fixed.θ L)) := by
    unfold γ
    rw [hseam, add_sub_cancel_right]
  have he' : γ t + 2*π*I = χ (point t (2*π)) := sub_add_cancel ..
  rw [he'] at hx ⊢
  rw [he] at hy ⊢
  exact ⟨hi _ (hb t) hy, hi _ (ht t) (slabX hx)⟩

structure Welded (L T : ℝ) (σ : ℂ → ℂ) : Prop extends Ordered L T σ where
  seam : SeamGerm L T σ

namespace Welded
variable (g : Welded L T σ)
include g

theorem identity (hv : v ∈ closedFlat (T-π) T) :
    Fixed.J₀ L (σ v) = Complex.exp ((L:ℂ) * Fixed.J₀ L (σ (v + 2*π*I))) := by
  have h₁ : AnalyticOnNhd ℂ (Fixed.J₀ L ∘ σ) (closedFlat (T-π) T) :=
    fun _ hz => g.physical_analytic (slabY hz) (g.regularY hz)
  have h₂ : AnalyticOnNhd ℂ (fun z => Complex.exp
      ((L:ℂ) * Fixed.J₀ L (σ (z + 2*π*I)))) (closedFlat (T-π) T) := by
    intro z hz
    have hu : z + 2*π*I ∈ closedFlat (T+π) (T+2*π) := by
      simp only [closedFlat,mem_setOf_eq,Complex.add_im,Complex.mul_I_im,Complex.mul_re,
        Complex.re_ofNat,Complex.im_ofNat,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,mem_Icc]
      constructor <;> linarith [hz.1, hz.2]
    have h : AnalyticAt ℂ (fun u : ℂ => u + 2*π*I) z := analyticAt_id.add analyticAt_const
    exact (analyticAt_const.mul ((g.physical_analytic (slabX hu) (g.regularX hu)).comp
      (f := fun u : ℂ => u + 2*π*I) h)).cexp'
  have hs : Convex ℝ (closedFlat (T-π) T) :=
    (convex_halfSpace_im_ge _).inter (convex_halfSpace_im_le _)
  obtain ⟨z,hz,he⟩ := g.seam
  exact h₁.eqOn_of_preconnected_of_frequently_eq h₂ hs.isPreconnected hz he hv

theorem Y_eq (hw : w ∈ away T) :
    image L (X L T σ) w = Fixed.J₀ L (σ (liftY T w)) := by
  rw [g.identity (liftY_away g.angle hw), ← liftX_eq, image, X_eq L σ hw]

theorem Y_zero : image L (X L T σ) 0 = 1 := by simp [image, g.X_zero]

theorem arc (hw : w ∈ sphere (0:ℂ) 1 \ corners T) :
    U L T σ w = w * arcChart L T (X L T σ) w (conj w) := by
  have hm : w ∈ away T := ⟨sphere_subset_closedBall hw.1,hw.2⟩
  have hn : w ≠ 0 := norm_ne_zero_iff.mp ((mem_sphere_zero_iff_norm.mp hw.1).trans_ne one_ne_zero)
  rw [g.U_chart hm hn, liftZ_side g.angle hw, arcChart]
  split
  · rw [X_eq L σ (Contour.conj_away hm)]
  rw [g.Y_eq (Contour.conj_away hm)]

end Welded
end TetrationEnergy.Single.Maps

import TetrationEnergy.Single.Warp.WarpInverse
import Mathlib.Analysis.Calculus.Deriv.Star

/-! The derivative symmetry and one point of the imaginary axis determine
the reflection law on the entire closed fundamental band. -/

set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Warp
open Set
open scoped ComplexConjugate

variable {σ : ℂ → ℂ} {b t : ℝ → ℝ} {a : ℝ} {z w : ℂ}

theorem band_connected (hb : Continuous b) (ht : Continuous t) (ho : ∀ x, b x < t x) :
    IsPreconnected (band b t) := by
  let F (w : ℂ) := point w.re (b w.re + w.im * (t w.re - b w.re))
  have hc : Continuous F := by unfold F point; fun_prop
  have he : F '' flat 0 1 = band b t := by
    apply Set.Subset.antisymm
    · rintro _ ⟨w,hw,rfl⟩
      apply point_band.mpr
      have h₁ := mul_pos hw.1 (sub_pos.mpr (ho w.re))
      have h₂ := mul_lt_mul_of_pos_right hw.2 (sub_pos.mpr (ho w.re))
      constructor <;> linarith
    · intro z hz
      let u := (z.im - b z.re) / (t z.re - b z.re)
      have hp := sub_pos.mpr (ho z.re)
      have hu : u ∈ Ioo 0 1 := ⟨div_pos (sub_pos.mpr hz.1) hp,
        (div_lt_one hp).mpr (sub_lt_sub_right hz.2 _)⟩
      refine ⟨point z.re u,point_flat.mpr hu,?_⟩
      simp only [F,point_re,point_im,u,div_mul_cancel₀ _ hp.ne',add_sub_cancel,point_parts]
  rw [← he]
  exact (flat_convex 0 1).isPreconnected.image _ hc.continuousOn

theorem reflect_axis (hz : z.re = 0) : -conj z = z := by
  apply Complex.ext <;> simp [hz]

namespace Vertical
variable (v : Vertical b t a σ)
include v

/-- A common derivative determines two continuous functions on the closed band
as soon as they agree at one point. The anchor is allowed on the edge. -/
theorem unique_primitive {f : ℂ → ℂ} (hc : ContinuousOn f (closedBand b t))
    (hd : ∀ z ∈ band b t, HasDerivAt f (deriv σ z) z)
    (hw : w ∈ closedBand b t) (he : f w = σ w) : EqOn f σ (closedBand b t) := by
  obtain ⟨c,hc'⟩ := (band_open v.bottom v.top).exists_eq_add_of_deriv_eq
    (band_connected v.bottom v.top v.ordered)
    (show DifferentiableOn ℂ f (band b t) from fun z hz =>
      (hd z hz).differentiableAt.differentiableWithinAt) v.diff (fun z hz => (hd z hz).deriv)
  have he' := hc'.of_subset_closure hc (v.continuous.add continuousOn_const)
    (band_subset b t) (closedBand_subset_closure v.ordered)
  have hz := he' hw
  rw [he] at hz
  have h₀ : c = 0 := by simpa using hz.symm
  simpa [h₀] using he'

theorem reflect_of_deriv
    (hb : ∀ x, b (-x) = b x) (ht : ∀ x, t (-x) = t x)
    (hs : ∀ u ∈ band b t, deriv σ (-conj u) = conj (deriv σ u))
    (hw : w ∈ closedBand b t) (hx : w.re = 0) (hy : (σ w).re = 0) :
    ∀ u ∈ closedBand b t, σ (-conj u) = -conj (σ u) := by
  let f (u : ℂ) := -conj (σ (-conj u))
  have hc : ContinuousOn f (closedBand b t) := by
    have hm : MapsTo (fun z : ℂ => -conj z) (closedBand b t) (closedBand b t) := by
      intro u hu
      simpa only [closedBand,mem_setOf_eq,Complex.neg_re,Complex.neg_im,
        Complex.conj_re,Complex.conj_im,neg_neg,hb,ht] using hu
    have h' := v.continuous.comp (by fun_prop) hm
    exact (Complex.continuous_conj.comp_continuousOn h').neg
  have hd (u : ℂ) (hu : u ∈ band b t) : HasDerivAt f (deriv σ u) u := by
    have hm : -conj u ∈ band b t := by
      simpa only [band,mem_setOf_eq,Complex.neg_re,Complex.neg_im,
        Complex.conj_re,Complex.conj_im,neg_neg,hb,ht] using hu
    have h' := (v.strict_deriv hm).hasDerivAt.conj_conj
    rw [map_neg,starRingEnd_self_apply,hs u hu,starRingEnd_self_apply] at h'
    have he := (h'.comp_of_eq u (hasDerivAt_id u).neg rfl).neg
    simpa [f,Function.comp_def] using! he
  have h₀ : f w = σ w := by unfold f; rw [reflect_axis hx,reflect_axis hy]
  intro u hu
  have he := congrArg (fun z : ℂ => -conj z) (v.unique_primitive hc hd hw h₀ hu)
  simpa [f] using he

end Vertical
end TetrationEnergy.Single.Warp

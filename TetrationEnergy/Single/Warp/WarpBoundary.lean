import TetrationEnergy.Single.Warp.WarpNormalize
import TetrationEnergy.Single.Warp.WarpSymmetry

/-! From the parametrized seam γ to an actual pair of continuous graphs.
The lower bound is in the form supplied by integration of Re γ'. -/

set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Warp
open Set Real
open Complex (I)
open scoped ComplexConjugate

variable {σ : ℂ → ℂ} {γ : ℝ → ℂ} {g : ℝ → ℝ} {a d θ : ℝ}

structure Seam (γ : ℝ → ℂ) (d : ℝ) : Prop where
  positive : 0 < d
  continuous : Continuous γ
  lower : ∀ x y, x ≤ y → d*(y-x) ≤ (γ y - γ x).re

def parameter (γ : ℝ → ℂ) : ℝ → ℝ := Function.invFun fun s => (γ s).re

/-- Lower edge of the unnormalized strip in the v-plane. -/
def bottom (γ : ℝ → ℂ) (x : ℝ) := (γ (parameter γ x)).im - 2*π

namespace Seam
variable (p : Seam γ d)
include p

theorem re_bijective :
    StrictMono (fun s => (γ s).re) ∧ Function.Surjective (fun s => (γ s).re) :=
  increasing_bijective p.positive (Complex.continuous_re.comp p.continuous) p.lower

theorem parameter_spec (x : ℝ) : (γ (parameter γ x)).re = x :=
  Function.rightInverse_invFun p.re_bijective.2 x

theorem parameter_left (s : ℝ) : parameter γ (γ s).re = s :=
  Function.leftInverse_invFun p.re_bijective.1.injective s

theorem parameter_continuous : Continuous (parameter γ) := by
  let e := p.re_bijective.1.orderIsoOfSurjective _ p.re_bijective.2
  have he : parameter γ = e.symm := by
    funext x
    apply e.injective
    rw [e.apply_symm_apply]
    exact p.parameter_spec x
  rw [he]
  exact e.symm.continuous

theorem continuous_bottom : Continuous (bottom γ) :=
  (Complex.continuous_im.comp (p.continuous.comp p.parameter_continuous)).sub continuous_const

theorem on_top (s : ℝ) : (γ s).im = upper (bottom γ) (γ s).re := by
  rw [upper,bottom,p.parameter_left,sub_add_cancel]

theorem top_point (x : ℝ) : point x (upper (bottom γ) x) = γ (parameter γ x) := by
  apply Complex.ext
  · rw [point_re,p.parameter_spec]
  · rw [point_im,upper,bottom,sub_add_cancel]

theorem bottom_point (x : ℝ) : point x (bottom γ x) = γ (parameter γ x) - 2*(π:ℂ)*I := by
  apply Complex.ext <;> simp [bottom,p.parameter_spec]

theorem flat_boundary (ht : ∀ s, σ (γ s) = point s (2*π))
    (hb : ∀ s, σ (γ s - 2*(π:ℂ)*I) = point (g s) θ) :
    FlatBoundary σ (bottom γ) (upper (bottom γ)) θ (2*π) := by
  intro x
  simp only [vertical,p.top_point,p.bottom_point,ht,hb,point_im,and_self]

theorem bottom_even (hs : ∀ s, γ (-s) = -conj (γ s)) (x : ℝ) :
    bottom γ (-x) = bottom γ x := by
  have he : parameter γ (-x) = -parameter γ x := by
    apply p.re_bijective.1.injective
    simp only [p.parameter_spec,hs,Complex.neg_re,Complex.conj_re]
  simp [bottom,he,hs]

theorem toVertical (hc : ContinuousOn σ (closedBand (bottom γ) (upper (bottom γ))))
    (hd : DifferentiableOn ℂ σ (band (bottom γ) (upper (bottom γ))))
    (ha : 0 < a) (hl : ∀ v ∈ band (bottom γ) (upper (bottom γ)), a ≤ (deriv σ v).re) :
    Vertical (bottom γ) (upper (bottom γ)) a σ :=
  vertical_of_period p.continuous_bottom hc hd ha hl

theorem reflection (v : Vertical (bottom γ) (upper (bottom γ)) a σ)
    (hs : ∀ s, γ (-s) = -conj (γ s))
    (hd : ∀ z ∈ band (bottom γ) (upper (bottom γ)), deriv σ (-conj z) = conj (deriv σ z))
    (ht : σ (γ 0) = point 0 (2*π)) :
    ∀ z ∈ closedBand (bottom γ) (upper (bottom γ)), σ (-conj z) = -conj (σ z) := by
  have hm : γ 0 ∈ closedBand (bottom γ) (upper (bottom γ)) := by
    change (γ 0).im ∈ Icc _ _
    rw [p.on_top]
    exact right_mem_Icc.mpr (v.ordered _).le
  have hx : (γ 0).re = 0 := by
    have he := congrArg Complex.re (hs 0)
    rw [neg_zero,Complex.neg_re,Complex.conj_re] at he
    linarith
  exact v.reflect_of_deriv (p.bottom_even hs) (fun x => by simp [upper,p.bottom_even hs])
    hd hm hx (by rw [ht,point_re])

/-- The normalized inverse and the two seam equations follow from the
boundary primitive and derivative symmetry, before any analytic continuation. -/
theorem welded (v : Vertical (bottom γ) (upper (bottom γ)) a σ)
    (hs : ∀ s, γ (-s) = -conj (γ s))
    (hd : ∀ z ∈ band (bottom γ) (upper (bottom γ)), deriv σ (-conj z) = conj (deriv σ z))
    (hθ : θ ≤ π) (ht : ∀ s, σ (γ s) = point s (2*π))
    (hb : ∀ s, σ (γ s - 2*(π:ℂ)*I) = point (g s) θ) :
    ∃ c : ℝ, let τ := move c (bottom γ)
             let χ := chi (translate c σ) τ (upper τ)
             Vertical τ (upper τ) a (translate c σ) ∧
             FlatBoundary (translate c σ) τ (upper τ) θ (2*π) ∧
             χ (point 0 π) = point 0 π ∧
             (∀ r, χ (point r (2*π)) = χ (point (g r) θ) + 2*(π:ℂ)*I) ∧
             (∀ r, χ (point r (2*π)) = γ r + (c:ℂ)*I) := by
  have hf := p.flat_boundary ht hb
  obtain ⟨c,hc⟩ := v.normalized_seam hf (p.bottom_even hs)
    (p.reflection v hs hd (ht 0)) hθ p.on_top ht hb
  exact ⟨c,by simpa only [move_upper] using v.translated c,
    by simpa only [move_upper] using hf.translate c,hc⟩

end Seam
end TetrationEnergy.Single.Warp

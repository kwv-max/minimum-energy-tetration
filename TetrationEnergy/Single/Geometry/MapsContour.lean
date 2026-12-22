import TetrationEnergy.Single.Geometry.MapsCharts
import TetrationEnergy.Single.Contour.ContourCertificate

/-! The normalized inverse at iπ identifies the residue used for the
exterior with the derivative used for the contour. -/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Maps
open Set Filter Topology Metric Real Warp
open Complex (I)
open scoped ComplexConjugate
variable {L T d : ℝ} {σ χ b₀ : ℂ → ℂ}

theorem axis_mem (hc : Fixed.Certificate L) (t : ℝ) :
    Contour.axis t ∈ flat (Fixed.θ L) (2*π) := by
  simpa [flat,Contour.axis] using
    (show π ∈ Ioo (Fixed.θ L) (2*π) from ⟨hc.root.angle.2, by linarith [pi_pos]⟩)

namespace Extension
variable (e : Extension L T σ)
include e

theorem inverse_deriv (hi : Compatible L T χ σ)
    (ha : AnalyticAt ℂ χ (Contour.axis 0)) (hz : χ (Contour.axis 0) = π*I) :
    deriv χ (Contour.axis 0) = (deriv σ (π*I))⁻¹ := by
  have hm : χ (Contour.axis 0) ∈ flat (T-π) (T+2*π) := by
    rw [hz, flat, mem_setOf, Complex.mul_I_im, Complex.ofReal_re]
    constructor <;> linarith [e.angle.1, e.angle.2, pi_pos]
  have hr : σ ∘ χ =ᶠ[𝓝 (Contour.axis 0)] id := by
    filter_upwards [(flat_open _ _).eventually_mem (axis_mem e.certificate 0),
      ha.continuousAt.eventually ((flat_open _ _).eventually_mem hm)] with z hs ht
    exact hi _ (flat_subset _ _ hs) (flat_subset _ _ ht)
  have hd := (e.analytic _ (flat_subset _ _ hm)).differentiableAt.hasDerivAt.comp
    (Contour.axis 0) ha.differentiableAt.hasDerivAt
  have he := hd.unique ((hasDerivAt_id _).congr_of_eventuallyEq hr)
  rw [hz] at he
  exact (inv_eq_of_mul_eq_one_right he).symm

theorem capacity_eq (hi : Compatible L T χ σ) (h : Contour.PoleLift d χ) :
    capacity L T σ = Fixed.Y L * d / sin T := by
  rw [capacity, ← e.inverse_deriv hi (h.analytic 0 (by constructor <;> norm_num)) h.center,
    h.slope, Complex.ofReal_re]

theorem radius (hi : Compatible L T χ σ) (h : Contour.PoleLift d χ)
    (hc : Contour.BaseBounds L T d) : 1 < capacity L T σ := hc.radius (e.capacity_eq hi h)

end Extension

namespace Ordered
variable (g : Ordered L T σ)
include g

theorem contourMaps (hi : Compatible L T χ σ) (h : Contour.PoleLift d χ)
    (p : Contour.PoleParameters T d (Fixed.m L) (Fixed.Y L)) :
    Contour.StripMaps L T χ σ (U L T σ) := by
  apply g.stripMaps
  intro t ht
  apply hi _ (flat_subset _ _ (axis_mem g.certificate t))
  have hm := h.outer p (Ioc_subset_Icc_self ht)
  rw [Contour.inOuter, add_comm π] at hm
  exact slabZ (Ioo_subset_Icc_self hm)

end Ordered

namespace Welded
variable (g : Welded L T σ)
include g

theorem contour (hi : Compatible L T χ σ) (h : Contour.PoleLift d χ)
    (hc : Contour.BaseBounds L T d) : Contour.ExteriorPath (capacity L T σ) T (U L T σ) :=
  (g.contourMaps hi h hc.parameters.2).exteriorPath h hc.parameters.2
    g.certificate.Y_range.1.le (g.capacity_eq hi h) g.inside g.outside
    fun _ hw => g.X_reflect (ball_subset_away _ hw)

theorem contour_of_fit (hi : Compatible L T χ σ)
    (hc : Contour.BaseBounds L T (deriv χ (Contour.axis 0)).re)
    (ha : AnalyticOnNhd ℂ χ (flat (Fixed.θ L) (2*π)))
    (hr : ∀ z ∈ closedFlat (Fixed.θ L) (2*π), χ (-conj z) = -conj (χ z))
    (hz : χ (point 0 π) = point 0 π) (hf : Contour.PoleFit L χ b₀) :
    1 < capacity L T σ ∧ Contour.ExteriorPath (capacity L T σ) T (U L T σ) := by
  have h := hf.lift g.certificate ha hr hz
  exact ⟨g.radius hi h hc, g.contour hi h hc⟩

end Welded
end TetrationEnergy.Single.Maps

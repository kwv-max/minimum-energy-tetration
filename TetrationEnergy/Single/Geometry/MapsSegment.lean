import TetrationEnergy.Single.Geometry.MapsImage
import TetrationEnergy.Single.Estimates.Quotient

/-! The real segment lies in the open union. The proof uses the vertical
interval in the image strip and the normalizations at 0 and 1. -/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Maps
open Set Filter Topology Metric Real Warp
open Complex (I)
open scoped ComplexConjugate
variable {L T : ℝ} {σ : ℂ → ℂ} {v : ℂ}

theorem J_axis (L t : ℝ) :
    ((Fixed.J₀ L (point 0 t)).re : ℂ) = Fixed.J₀ L (point 0 t) := by
  have h := J_reflect L (point 0 t)
  rw [show -conj (point 0 t) = point 0 t by apply Complex.ext <;> simp] at h
  exact Complex.conj_eq_iff_re.mp h.symm

theorem axis_point (hv : v.re = 0) : point 0 v.im = v := by rw [← hv, point_parts]

namespace Extension
variable (e : Extension L T σ)
include e

theorem im_axis (hv : v ∈ slab T) (hr : v.re = 0) : (σ v).re = 0 := by
  have h := e.axis_re (y := v.im) hv
  rwa [axis_point hr] at h

end Extension

namespace Welded
variable (g : Welded L T σ)
include g

theorem segment : CoversUnit L (X L T σ) := by
  let S := Ioo (profile σ 0 (T+π) - 2*π) (profile σ 0 T)
  let F := fun t : ℝ => (Fixed.J₀ L (point 0 t)).re
  have hs (t : ℝ) : point 0 t ∈ regionU σ T ↔ t ∈ S := by simp [S, regionU]
  have hc : ContinuousOn F S := by
    intro t ht
    have h := (J_analytic L (g.regularU ((hs t).mpr ht))).continuousAt
    exact (Complex.continuous_re.continuousAt.comp
      (h.comp (point_continuous 0).continuousAt)).continuousWithinAt
  let p := down (σ (liftX T 0))
  let q := σ (liftY T 0)
  have h₀ : (0 : ℂ) ∈ disk := mem_ball_self zero_lt_one
  have hp : p ∈ regionU σ T :=
    g.subX (g.horizontal.imageX.mapsTo ((liftX_bij g.angle).mapsTo h₀))
  have hq : q ∈ regionU σ T :=
    g.subY (g.horizontal.imageY.mapsTo ((liftY_bij g.angle).mapsTo h₀))
  have hp' : p.re = 0 := by
    rw [show p = down (σ (liftX T 0)) from rfl, down_re]
    apply g.im_axis (slabX (liftX_away g.angle (zero_away T)))
    simp [liftX_zero g.angle]
  have hq' : q.re = 0 := by
    apply g.im_axis (slabY (liftY_away g.angle (zero_away T)))
    simp [liftY, logParam_zero g.angle]
  have hpS : p.im ∈ S := (hs _).mp (by rw [axis_point hp']; exact hp)
  have hqS : q.im ∈ S := (hs _).mp (by rw [axis_point hq']; exact hq)
  have hFp : F p.im = 0 := by
    unfold F
    rw [axis_point hp', show Fixed.J₀ L p = X L T σ 0 by
      rw [X_eq L σ (zero_away T)]; exact J_down _ _, g.X_zero, Complex.zero_re]
  have hFq : F q.im = 1 := by
    unfold F
    rw [axis_point hq', show Fixed.J₀ L q = image L (X L T σ) 0 from
      (g.Y_eq (zero_away T)).symm, g.Y_zero, Complex.one_re]
  have hr := isPreconnected_Ioo.intermediate_value hpS hqS hc
  rw [hFp, hFq] at hr
  intro x hx
  obtain ⟨t,ht,rfl⟩ := hr hx
  rw [g.region_eq]
  exact ⟨_,(hs t).mpr ht,(J_axis L t).symm⟩

end Welded
end TetrationEnergy.Single.Maps

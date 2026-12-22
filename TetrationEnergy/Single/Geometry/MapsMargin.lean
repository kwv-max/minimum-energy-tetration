import TetrationEnergy.Single.Geometry.MapsImage
import TetrationEnergy.Single.Geometry.MapsMaximum
import TetrationEnergy.Single.Geometry.MapsStep

/-!
# The physical margin from the central edge estimates of §5

Only the two central angle bounds are inputs. The lower edge is bounded
by evaluating the exponential one period up, as in (2). No estimate on
the location of that input abscissa is needed.
-/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Maps
open Set Filter Topology Real Warp
open Complex (I)
variable {L T d κ : ℝ} {σ : ℂ → ℂ}

namespace Ordered

variable (g : Ordered L T σ)
include g

theorem overlap_bound (hc : Contour.BaseBounds L T d)
    (hκ : κ = Fixed.Y L*d/sin T)
    (hupper : ∀ x, |x| ≤ 5.5 → profile σ x (T+2*π) - 2*π ∈ Icc 0 (Fixed.θ L))
    (hlower : ∀ x, |x| ≤ 5.5 →
      gauge (Fixed.J₀ L (point x (profile σ x (T-π)))) ≤ κ - 0.03) :
    ∀ z ∈ overlap σ T, gauge (Fixed.J₀ L z) ≤ κ - 0.03 := by
  have ho : T-π ≤ T+2*π := by linarith [pi_pos]
  have hb := g.horizontal.graph_continuous (left_mem_Icc.mpr ho)
  have ht := (g.horizontal.graph_continuous (right_mem_Icc.mpr ho)).sub
    (continuous_const (y := 2*π))
  apply gauge_on_band hb ht (fun _ hz =>
    J_analytic _ (g.regularU (overlap_edges g.order hz))) (by norm_num) hlower
  · intro x hx
    have hm : point x (profile σ x (T+2*π) - 2*π) ∈ regionU σ T := by
      apply overlap_edges g.order
      rw [point_closedBand]
      exact right_mem_Icc.mpr (g.order x).overlap.le
    have h := sector_gauge g.certificate (by rw [point_im]; exact hupper x hx) (g.regularU hm)
    exact h.trans ((endpoint_estimates hc hκ).1.trans (by linarith))
  intro z hz
  exact (tail_both hc hκ (by linarith : 5 ≤ |z.re|)).1

end Ordered

namespace Welded

variable (g : Welded L T σ)
include g

/-- The input abscissa t₁ for the lower boundary equation (2). -/
def inputReal (σ : ℂ → ℂ) (T x : ℝ) :=
  (σ (source σ x (T-π) + 2*π*I)).re

theorem lower_edge (x : ℝ) :
    Fixed.J₀ L (point x (profile σ x (T-π))) =
      Complex.exp ((L:ℂ) * Fixed.J₀ L
        (point (inputReal σ T x) (profile σ (inputReal σ T x) (T+π) - 2*π))) := by
  let v := source σ x (T-π)
  let u := v + 2*π*I
  have hv : v ∈ closedFlat (T-π) T := by
    rw [show v = point (abscissa σ x (T-π)) (T-π) from rfl, point_closedFlat]
    exact left_mem_Icc.mpr (sub_le_self _ pi_pos.le)
  have hu : u.im = T+π := by
    simp [u,v,source]
    ring
  have hm : u ∈ closedFlat T (T+π) := by
    rw [closedFlat, mem_setOf, hu]
    exact right_mem_Icc.mpr (le_add_of_nonneg_right pi_pos.le)
  have hh := g.horizontal.profile_recover (slabZ hm)
  rw [hu] at hh
  have he : point (inputReal σ T x) (profile σ (inputReal σ T x) (T+π) - 2*π) = down (σ u) := by
    apply Complex.ext
    · rw [point_re, down_re]
      rfl
    rw [point_im, down_im]
    exact congrArg (fun t => t - 2*π) hh
  rw [he, J_down, ← g.horizontal.source_spec x (left_mem_Icc.mpr
    (by linarith [pi_pos] : T-π ≤ T+2*π))]
  exact g.identity hv

theorem lower_bound (hc : Contour.BaseBounds L T d)
    (hκ : κ = Fixed.Y L*d/sin T)
    (hfloor : ∀ x, |x| ≤ 5 → profile σ x (T+π) - 2*π ∈ Icc (-2.43) 0)
    (x : ℝ) : gauge (Fixed.J₀ L (point x (profile σ x (T-π)))) ≤ κ - 0.03 := by
  rw [g.lower_edge]
  apply lower_step hc hκ
  rw [point_im, point_re]
  exact hfloor _

theorem closed_margin (hc : Contour.BaseBounds L T d)
    (hκ : κ = Fixed.Y L*d/sin T)
    (hupper : ∀ x, |x| ≤ 5.5 → profile σ x (T+2*π) - 2*π ∈ Icc 0 (Fixed.θ L))
    (hfloor : ∀ x, |x| ≤ 5 → profile σ x (T+π) - 2*π ∈ Icc (-2.43) 0) :
    closure (X L T σ '' disk ∩ image L (X L T σ) '' disk) ⊆
      {z | gauge z ≤ κ - 0.03} := by
  rw [g.overlap_eq]
  apply closure_minimal _ (isClosed_le gauge_continuous continuous_const)
  rintro _ ⟨z,hz,rfl⟩
  exact g.overlap_bound hc hκ hupper (fun x _ => g.lower_bound hc hκ hfloor x) _ hz

theorem margin (hc : Contour.BaseBounds L T d)
    (hκ : κ = Fixed.Y L*d/sin T)
    (hupper : ∀ x, |x| ≤ 5.5 → profile σ x (T+2*π) - 2*π ∈ Icc 0 (Fixed.θ L))
    (hfloor : ∀ x, |x| ≤ 5 → profile σ x (T+π) - 2*π ∈ Icc (-2.43) 0) :
    closure (X L T σ '' disk ∩ image L (X L T σ) '' disk) ⊆ tube κ :=
  fun _ hz => lt_of_le_of_lt (g.closed_margin hc hκ hupper hfloor hz)
    (sub_lt_self _ (by norm_num : (0:ℝ) < 0.03))

/-- Inequality (3), simultaneously for every center on the real unit segment. -/
theorem segment_margin (hc : Contour.BaseBounds L T d)
    (hκ : κ = Fixed.Y L*d/sin T)
    (hupper : ∀ x, |x| ≤ 5.5 → profile σ x (T+2*π) - 2*π ∈ Icc 0 (Fixed.θ L))
    (hfloor : ∀ x, |x| ≤ 5 → profile σ x (T+π) - 2*π ∈ Icc (-2.43) 0)
    {z : ℂ} (hz : z ∈ closure (X L T σ '' disk ∩ image L (X L T σ) '' disk))
    {p : ℝ} (hp : p ∈ Icc 0 1) : ‖z - (p:ℂ)‖ ≤ κ - 0.03 := by
  have h : gauge z ≤ κ - 0.03 := g.closed_margin hc hκ hupper hfloor hz
  obtain ⟨h₀,h₁⟩ := max_le_iff.mp h
  have hp' := sub_nonneg.mpr hp.2
  rw [show z - (p:ℂ) = ((1-p:ℝ):ℂ)*z + (p:ℂ)*(z-1) by push_cast; ring]
  apply (norm_add_le _ _).trans
  rw [norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,
    Real.norm_of_nonneg hp',Real.norm_of_nonneg hp.1]
  exact (add_le_add (mul_le_mul_of_nonneg_left h₀ hp')
    (mul_le_mul_of_nonneg_left h₁ hp.1)).trans (by apply le_of_eq; ring)

end Welded
end TetrationEnergy.Single.Maps

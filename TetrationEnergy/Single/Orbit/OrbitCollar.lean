import TetrationEnergy.Single.Orbit.OrbitReal
import TetrationEnergy.Single.Fixed.FixedPoint

/-! The same lifted function also extends the original closed welding to
a uniform collar, independently of the first extension. The two boundary
derivatives are the limiting derivatives D of the second welding. -/

set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Orbit
open Set Complex Warp Fixed Filter Topology
open scoped Real ComplexConjugate

variable {L : ℝ} {ψ D : ℂ → ℂ} {z w : ℂ}

def collar (L : ℝ) := flat (-0.5) (θ L + 0.5)

theorem core_collar (L : ℝ) : core L ⊆ collar L := by
  intro v hv
  exact ⟨by linarith only [hv.1],by linarith only [hv.2]⟩

theorem collar_zone (h : Certificate L) : collar L ⊆ zone := by
  intro v hv
  exact Or.inl (abs_lt.mpr ⟨by linarith only [hv.1],by linarith only [hv.2,h.theta.2]⟩)

theorem collar_decompose (h : Certificate L) (hz : z ∈ collar L) :
    z ∈ basin L ∨ ∃ v ∈ basin L, advance L v = z := by
  rcases lt_or_ge z.im (θ L) with hi|hi
  · exact Or.inl ⟨hi,Or.inl (by linarith only [hz.1])⟩
  have hu : |(z - (θ L:ℂ)*I).im| ≤ 0.73 * θ L := by
    rw [sub_im,mul_I_im,ofReal_re,abs_of_nonneg (sub_nonneg.mpr hi)]
    linarith only [hz.2,h.theta.1]
  obtain ⟨v,⟨hv,he⟩,_⟩ := h.G_unique_preimage hu
  exact Or.inr ⟨v,⟨(abs_lt.mp hv).2,Or.inl (by linarith only [(abs_lt.mp hv).1,h.theta.2])⟩,
    by rw [advance,he,sub_add_cancel]⟩

theorem core_decompose (h : Certificate L) (hz : z ∈ core L) :
    z ∈ half L ∨ ∃ t : ℝ, advance L t = z := by
  rcases hz.2.eq_or_lt with hi|hi
  · obtain ⟨t,ht⟩ := h.g_bijective.2 z.re
    exact Or.inr ⟨t,by rw [advance_real h,ht,← hi,re_add_im]⟩
  exact Or.inl ⟨hz.1,hi⟩

namespace Sewing
variable (p : Sewing L ψ D) (h : Certificate L)
include p h

theorem lifted_advanced_deriv (hz : z ∈ basin L) :
    HasDerivAt (lifted L ψ) (deriv (low L ψ) z * (deriv (G L) z)⁻¹) (advance L z) := by
  have hm := basin_zone h hz
  have hd := (p.low_regular h hz).1.hasDerivAt
  have hc := hd.comp_of_eq _ (back_deriv h hm).hasDerivAt (back_advance h hm).symm
  apply (hc.add_const period).congr_of_eventuallyEq
  rw [← (advance_deriv h hm).map_nhds_eq (h.G_deriv_ne (zone_chart hm))]
  apply eventually_map.mpr
  filter_upwards [(basin_open L).eventually_mem hz] with v hv
  rw [lifted_advance h ψ hv,lifted_low _ _ hv.1]
  simp only [Function.comp_apply,back_advance h (basin_zone h hv)]

theorem lifted_collar (hz : z ∈ collar L) :
    AnalyticAt ℂ (lifted L ψ) z ∧ deriv (lifted L ψ) z ≠ 0 := by
  have hd (w : ℂ) (hw : w ∈ collar L) :
      DifferentiableAt ℂ (lifted L ψ) w ∧ deriv (lifted L ψ) w ≠ 0 := by
    rcases collar_decompose h hw with hm|⟨v,hv,rfl⟩
    · have he := lifted_eventually_low L ψ hm.1
      exact ⟨(p.low_regular h hm).1.congr_of_eventuallyEq he,
        he.deriv_eq.trans_ne (p.low_regular h hm).2⟩
    · have hx := p.lifted_advanced_deriv h hv
      exact ⟨hx.differentiableAt,hx.deriv.trans_ne (mul_ne_zero (p.low_regular h hv).2
        (inv_ne_zero (h.G_deriv_ne (zone_chart (basin_zone h hv)))))⟩
  refine ⟨?_,(hd _ hz).2⟩
  rw [Complex.analyticAt_iff_eventually_differentiableAt]
  filter_upwards [(flat_open _ _).eventually_mem hz] with u hu using (hd u hu).1

theorem lifted_core (hz : z ∈ core L) :
    lifted L ψ z = ψ z ∧ HasDerivAt (lifted L ψ) (D z) z := by
  rcases core_decompose h hz with hm|⟨t,rfl⟩
  · exact ⟨lifted_self h ψ hm,(p.low_deriv_half h hm).congr_of_eventuallyEq
      (lifted_eventually_low L ψ hm.2)⟩
  · have ht := real_half h t
    have hh := half_basin L ht
    constructor
    · rw [lifted_advance h ψ hh,lifted_self h ψ ht,p.seam]
      rfl
    · have hd := p.lifted_advanced_deriv h hh
      rwa [(p.low_deriv_half h ht).deriv,← p.seam_slope h t,mul_inv_cancel_right₀
        (h.G_deriv_ne (zone_chart (basin_zone h hh)))] at hd

theorem core_injective : InjOn ψ (core L) := by
  have hd {u v : ℂ} (hu : u ∈ half L) (hv : v ∈ half L) (he : ψ u = ψ v) : u = v :=
    p.exp_bijective.injOn hu hv (congrArg exp he)
  have hn (t : ℝ) {v} (hv : v ∈ half L) : ψ (advance L t) ≠ ψ v := by
    rw [p.seam]
    intro he
    have hh := congrArg exp he
    rw [Complex.exp_periodic] at hh
    have hr := p.exp_bijective.injOn (real_half h t) hv hh
    rw [hr] at he
    exact period_ne (add_eq_left.mp he)
  intro u hu v hv he
  rcases core_decompose h hu with hu|⟨t,rfl⟩ <;> rcases core_decompose h hv with hv|⟨r,rfl⟩
  · exact hd hu hv he
  · exact (hn r hu he.symm).elim
  · exact (hn t hv he).elim
  · rw [p.seam,p.seam] at he
    exact congrArg (advance L) (hd (real_half h t) (real_half h r) (add_right_cancel he))

omit h in
theorem translates (w : ℂ) : ∃ z ∈ half L, ∃ n : ℤ, w = ψ z + n*period := by
  obtain ⟨z,hz,he⟩ := p.exp_bijective.surjOn (exp_ne_zero w)
  exact ⟨z,hz,exp_eq_exp_iff_exists_int.mp he.symm⟩

end Sewing
end TetrationEnergy.Single.Orbit

import TetrationEnergy.Single.Orbit.OrbitFundamental
import TetrationEnergy.Single.Orbit.OrbitAbel

/-! The normalized Abel coordinate on the physical fundamental domain.
Both its boundary germs are defined on open neighborhoods. Its integer
translates cover the plane, and on the central overlap it is the
coordinate of the two-disk construction. -/

set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Orbit
open Set Complex Fixed Warp Filter Topology
open scoped Real ComplexConjugate

variable {L T : ℝ} {σ ψ D : ℂ → ℂ} {x y z : ℂ}

def coreLog (L : ℝ) (ψ : ℂ → ℂ) := lifted L ψ ∘ Function.invFunOn (J₀ L) (collar L)

def coreAbel (L : ℝ) (ψ : ℂ → ℂ) (x : ℂ) :=
  (coreLog L ψ x - coreLog L ψ 1) / period

@[simp] theorem coreAbel_one (L : ℝ) (ψ : ℂ → ℂ) : coreAbel L ψ 1 = 0 := by simp [coreAbel]

theorem one_fundamental (h : Certificate L) : (1:ℂ) ∈ Orbit.fundamental L := by
  rw [← ofReal_one,fundamental_real h]
  exact ⟨h.m_range.2.le,(radius_gt h).le⟩

theorem coreLog_J (h : Certificate L) (ψ : ℂ → ℂ) (hz : z ∈ collar L) :
    coreLog L ψ (J₀ L z) = lifted L ψ z := by
  rw [coreLog,Function.comp_apply,(collar_inj h).leftInvOn_invFunOn hz]

theorem core_real_axis (h : Certificate L) (hz : z ∈ core L) (he : conj (J₀ L z) = J₀ L z) :
    z.re = 0 := by
  have hc := core_collar L hz
  have hm : -conj z ∈ collar L := by simpa [collar,flat] using hc
  have hr := congrArg Complex.re (collar_inj h hm hc ((Maps.J_reflect L z).trans he))
  rw [neg_re,conj_re] at hr
  linarith

theorem coreAbel_seam (h : Certificate L) (ψ : ℂ → ℂ) (t : ℝ) :
    ∀ᶠ x in 𝓝 (J₀ L t), coreAbel L ψ (exp (L*x)) = coreAbel L ψ x + 1 := by
  have ht := real_half h t
  have hb := half_basin L ht
  have hc := core_collar L (half_core L ht)
  have hv := core_collar L (real_advanced h t)
  have hn := (zone_chart (core_zone h (half_core L ht))).ne
  have ha := (Maps.J_analytic L hn).hasStrictDerivAt
  have hd := (advance_deriv h (basin_zone h hb)).hasDerivAt
  rw [← ha.map_nhds_eq (Maps.J_regular h hn)]
  apply eventually_map.mpr
  filter_upwards [(basin_open L).eventually_mem hb,(flat_open _ _).eventually_mem hc,
    hd.continuousAt.eventually ((flat_open _ _).eventually_mem hv)] with v hv₁ hv₂ hv₃
  have he : exp (L*J₀ L v) = J₀ L (advance L v) := h.G_seam (zone_chart (basin_zone h hv₁))
  rw [he,coreAbel,coreAbel,coreLog_J h ψ hv₃,coreLog_J h ψ hv₂,lifted_advance h ψ hv₁,
    add_sub_right_comm,add_div,div_self period_ne]

theorem coreAbel_step (h : Certificate L) (ψ : ℂ → ℂ) (hx : x ∈ Orbit.fundamental L)
    (hy : exp ((L:ℂ)*x) ∈ Orbit.fundamental L) :
    coreAbel L ψ (exp (L*x)) = coreAbel L ψ x + 1 := by
  obtain ⟨t,rfl⟩ := fundamental_step h hx hy
  exact (coreAbel_seam h ψ t).self_of_nhds

namespace Sewing
variable (p : Sewing L ψ D) (h : Certificate L)
include p h

theorem coreLog_on (hz : z ∈ core L) : coreLog L ψ (J₀ L z) = ψ z :=
  (coreLog_J h ψ (core_collar L hz)).trans (p.lifted_core h hz).1

theorem coreLog_deriv (hz : z ∈ core L) :
    HasDerivAt (coreLog L ψ) (D z * (deriv (J₀ L) z)⁻¹) (J₀ L z) := by
  have hn := (zone_chart (core_zone h hz)).ne
  have hb := (collar_inj h).leftInvOn_invFunOn (core_collar L hz)
  have hi := (Maps.J_analytic L hn).hasStrictDerivAt.to_local_left_inverse
    (g := Function.invFunOn (J₀ L) (collar L)) (Maps.J_regular h hn) (by
      filter_upwards [(flat_open _ _).eventually_mem (core_collar L hz)]
        with v hv using (collar_inj h).leftInvOn_invFunOn hv)
  exact (p.lifted_core h hz).2.comp_of_eq _ hi.hasDerivAt hb.symm

theorem coreAbel_regular (hx : x ∈ Orbit.fundamental L) :
    AnalyticAt ℂ (coreAbel L ψ) x ∧ deriv (coreAbel L ψ) x ≠ 0 := by
  obtain ⟨v,hv,rfl⟩ := (fundamental_bijective h).surjOn hx
  have hn := (zone_chart (core_zone h hv)).ne
  have hd := ((p.coreLog_deriv h hv).sub_const (coreLog L ψ 1)).div_const period
  refine ⟨?_,hd.deriv.trans_ne (div_ne_zero (mul_ne_zero (p.ne _ hv)
    (inv_ne_zero (Maps.J_regular h hn))) period_ne)⟩
  have hc := core_collar L hv
  have he := (collar_inj h).leftInvOn_invFunOn hc
  have ha : AnalyticAt ℂ (Function.invFunOn (J₀ L) (collar L)) (J₀ L v) := by
    rw [Complex.analyticAt_iff_eventually_differentiableAt,
      ← (Maps.J_analytic L hn).hasStrictDerivAt.map_nhds_eq (Maps.J_regular h hn)]
    apply eventually_map.mpr
    filter_upwards [(flat_open _ _).eventually_mem hc] with u hu
    have hh := (zone_chart (collar_zone h hu)).ne
    have hi := (Maps.J_analytic L hh).hasStrictDerivAt.to_local_left_inverse
      (g := Function.invFunOn (J₀ L) (collar L)) (Maps.J_regular h hh) (by
        filter_upwards [(flat_open _ _).eventually_mem hu]
          with w hw using (collar_inj h).leftInvOn_invFunOn hw)
    exact hi.hasDerivAt.differentiableAt
  have hg : AnalyticAt ℂ (coreLog L ψ) (J₀ L v) :=
    (p.lifted_collar h hc).1.comp_of_eq ha he
  exact (hg.sub analyticAt_const).div analyticAt_const period_ne

theorem coreAbel_injective : InjOn (coreAbel L ψ) (Orbit.fundamental L) := by
  intro x hx y hy he
  obtain ⟨u,hu,rfl⟩ := (fundamental_bijective h).surjOn hx
  obtain ⟨v,hv,rfl⟩ := (fundamental_bijective h).surjOn hy
  rw [coreAbel,coreAbel,p.coreLog_on h hu,p.coreLog_on h hv] at he
  exact congrArg (J₀ L) (p.core_injective h hu hv
    (sub_left_inj.mp ((div_left_inj' period_ne).mp he)))

theorem coreAbel_translates (w : ℂ) :
    ∃ x ∈ Orbit.fundamental L, ∃ n : ℤ, w = coreAbel L ψ x + n := by
  obtain ⟨z,hz,n,he⟩ := p.translates (w*period + coreLog L ψ 1)
  have hc := half_core L hz
  refine ⟨J₀ L z,(fundamental_bijective h).mapsTo hc,n,?_⟩
  rw [coreAbel,p.coreLog_on h hc,← sub_eq_iff_eq_add,eq_div_iff period_ne]
  linear_combination he

end Sewing

namespace Shape
variable (s : Shape L T σ)
include s

theorem logW_center (ψ : ℂ → ℂ) (hz : z ∈ core L) (hr : |z.re| ≤ 5.5) :
    logW L T σ ψ (J₀ L z) = coreLog L ψ (J₀ L z) :=
  (s.logW_J ψ (s.subY (s.center_Y hz hr))).trans
    (coreLog_J s.certificate ψ (core_collar L hz)).symm

theorem logW_one (ψ : ℂ → ℂ) : logW L T σ ψ 1 = coreLog L ψ 1 := by
  obtain ⟨u,hu,he⟩ := (fundamental_bijective s.certificate).surjOn (one_fundamental s.certificate)
  have hr := core_real_axis s.certificate hu (by rw [he,map_one])
  rw [← he]
  exact s.logW_center ψ hu (by rw [hr]; norm_num)

theorem abel_center (ψ : ℂ → ℂ) (hz : z ∈ core L) (hr : |z.re| ≤ 5.5) :
    abelValue L T σ ψ (J₀ L z) = coreAbel L ψ (J₀ L z) := by
  rw [abelValue,coreAbel,s.logW_center ψ hz hr,s.logW_one ψ]

end Shape
end TetrationEnergy.Single.Orbit

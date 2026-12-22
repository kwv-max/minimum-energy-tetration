import TetrationEnergy.Single.Orbit.OrbitCore
import TetrationEnergy.Single.Geometry.LensReal

/-! Agreement of the normalized coordinates and of their derivatives.
On the real interval up to m we first take an exponential step. The
resulting germ agrees with the physical two-chart coordinate through
the threshold m, including both end derivatives. -/

set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Orbit
open Set Complex Fixed Warp Filter Topology
open scoped Real ComplexConjugate

variable {L T x : ℝ} {σ ψ D : ℂ → ℂ} {z : ℂ}

namespace Sewing
variable (p : Sewing L ψ D) (h : Certificate L)
include p h

theorem coreAbel_exp (hz : z ∈ core L) :
    exp (period * coreAbel L ψ (J₀ L z)) = exp (ψ z) / exp (coreLog L ψ 1) := by
  rw [coreAbel,p.coreLog_on h hz,mul_div_cancel₀ _ period_ne,exp_sub]

theorem coreAbel_periodic_bijective :
    BijOn (fun x => exp (period * coreAbel L ψ x)) (lensHalf L) {0}ᶜ := by
  refine ⟨fun _ _ => exp_ne_zero _,?_,?_⟩
  · rintro _ ⟨u,hu,rfl⟩ _ ⟨v,hv,rfl⟩ he
    dsimp only at he
    rw [p.coreAbel_exp h (half_core L hu),p.coreAbel_exp h (half_core L hv),
      div_left_inj' (exp_ne_zero _)] at he
    exact congrArg (J₀ L) (p.exp_bijective.injOn hu hv he)
  · intro y hy
    obtain ⟨u,hu,hx⟩ := p.exp_bijective.surjOn (mul_ne_zero (show y ≠ 0 from hy)
      (exp_ne_zero (coreLog L ψ 1)))
    refine ⟨J₀ L u,mem_image_of_mem _ hu,?_⟩
    dsimp only
    rw [p.coreAbel_exp h (half_core L hu),div_eq_iff (exp_ne_zero _)]
    exact hx

theorem coreLog_reflect (hz : z ∈ Orbit.fundamental L) :
    coreLog L ψ (conj z) = -conj (coreLog L ψ z) := by
  obtain ⟨v,hv,rfl⟩ := (fundamental_bijective h).surjOn hz
  have hm : -conj v ∈ core L := by simpa [core,closedFlat] using hv
  rw [← Maps.J_reflect,p.coreLog_on h hv,p.coreLog_on h hm]
  rcases core_decompose h hv with hh|⟨t,rfl⟩
  · exact p.reflect v hh
  · rw [← advance_reflect h (core_zone h (half_core L (real_half h t))),
      conj_ofReal,← ofReal_neg,p.seam,p.seam]
    have he := p.reflect _ (real_half h t)
    rw [conj_ofReal,← ofReal_neg] at he
    rw [he]
    simp [map_ofNat]
    ring

theorem coreAbel_reflect (hz : z ∈ Orbit.fundamental L) :
    coreAbel L ψ (conj z) = conj (coreAbel L ψ z) := by
  have he := p.coreLog_reflect h (one_fundamental h)
  rw [map_one] at he
  have hh : conj period = -period := by simp [period,map_ofNat]
  rw [coreAbel,coreAbel,p.coreLog_reflect h hz,map_div₀,map_sub,hh,
    show conj (coreLog L ψ 1) = -coreLog L ψ 1 by rw [← neg_eq_iff_eq_neg]; exact he.symm]
  ring

end Sewing

namespace Shape
variable (s : Shape L T σ)
include s

theorem coreAbel_center_germ (ψ : ℂ → ℂ) (hz : z ∈ core L) (hr : |z.re| ≤ 5.5) :
    coreAbel L ψ =ᶠ[𝓝 (J₀ L z)] abelValue L T σ ψ := by
  have hu := s.subY (s.center_Y hz hr)
  have hn := s.regularU hu
  rw [← (Maps.J_analytic L hn).hasStrictDerivAt.map_nhds_eq (Maps.J_regular s.certificate hn)]
  apply eventually_map.mpr
  filter_upwards [s.openU.eventually_mem hu,(flat_open _ _).eventually_mem (core_collar L hz)]
    with v hv hc
  rw [coreAbel,abelValue,s.logW_J ψ hv,coreLog_J s.certificate ψ hc,s.logW_one ψ]

theorem coreAbel_lens_germ (ψ : ℂ → ℂ) (hx : (x:ℂ) ∈ lens L) :
    coreAbel L ψ =ᶠ[𝓝 (x:ℂ)] abelValue L T σ ψ := by
  obtain ⟨v,hv,he⟩ := hx
  have hr := lens_preimage_real s.certificate hv (by rw [he,conj_ofReal])
  rw [← he]
  exact s.coreAbel_center_germ ψ hv (by rw [hr]; norm_num)

theorem coreAbel_initial_germ (ψ : ℂ → ℂ) (hx : x ∈ Icc 0 (m L)) :
    (fun y => coreAbel L ψ (exp (L*y)) - 1) =ᶠ[𝓝 (x:ℂ)] abelValue L T σ ψ := by
  have he := s.coreAbel_lens_germ ψ (real_exp_mem_lens s.certificate hx)
  rw [ofReal_exp,ofReal_mul] at he
  have hc : Continuous (fun y : ℂ => exp (L*y)) := by fun_prop
  filter_upwards [s.X_regular_disk.open_image.eventually_mem (s.real_mem_X hx),
    hc.continuousAt.eventually he] with y hy he'
  rw [he',s.abel_step ψ hy,add_sub_cancel_right]

theorem coreAbel_real (p : Sewing L ψ D) (hx : x ∈ Icc (m L) ‖P L‖) :
    coreAbel L ψ x = ((alpha L T σ ψ x - 1 : ℝ) : ℂ) := by
  rw [(s.coreAbel_lens_germ ψ ((lens_real s.certificate).mpr hx)).self_of_nhds]
  exact s.abel_real p (Or.inr (s.real_mem_Y hx))

theorem coreAbel_initial (p : Sewing L ψ D) (hx : x ∈ Icc 0 (m L)) :
    coreAbel L ψ (exp ((L:ℂ)*(x:ℂ))) - 1 = ((alpha L T σ ψ x - 1 : ℝ) : ℂ) := by
  exact (s.coreAbel_initial_germ ψ hx).self_of_nhds.trans (s.abel_real p (Or.inl (s.real_mem_X hx)))

theorem coreAbel_speed (p : Sewing L ψ D) (hx : x ∈ Icc (m L) ‖P L‖) :
    deriv (coreAbel L ψ) x = Complex.ofReal (deriv (alpha L T σ ψ) x) :=
  (s.coreAbel_lens_germ ψ ((lens_real s.certificate).mpr hx)).deriv_eq.trans
    (s.abel_real_deriv p (Or.inr (s.real_mem_Y hx)))

theorem coreAbel_speed_initial (p : Sewing L ψ D) (hx : x ∈ Icc 0 (m L)) :
    deriv (coreAbel L ψ) (exp ((L:ℂ)*(x:ℂ))) * (exp ((L:ℂ)*(x:ℂ)) * L) =
      Complex.ofReal (deriv (alpha L T σ ψ) x) := by
  have hm := exp_mem_lens s.certificate hx
  rw [lens_eq_fundamental s.certificate] at hm
  have hd := (p.coreAbel_regular s.certificate hm).1.differentiableAt.hasDerivAt
  have hg := (((hasDerivAt_id' (x:ℂ)).const_mul (L:ℂ)).cexp)
  have he := ((hd.comp_of_eq (x:ℂ) hg rfl).sub_const (1:ℂ)).deriv
  rw [mul_one] at he
  exact he.symm.trans ((s.coreAbel_initial_germ ψ hx).deriv_eq.trans
    (s.abel_real_deriv p (Or.inl (s.real_mem_X hx))))

end Shape
end TetrationEnergy.Single.Orbit

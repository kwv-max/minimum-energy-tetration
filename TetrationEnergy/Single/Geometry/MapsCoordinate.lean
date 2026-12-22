import TetrationEnergy.Single.Geometry.MapsOrder

/-! Finite regularity, reflection and both end values of the physical coordinate. -/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Maps
open Set Filter Topology Real Warp Fixed
open Complex (I)
open scoped ComplexConjugate
variable {L T : ℝ} {σ : ℂ → ℂ} {z u v : ℂ}

theorem J_down (L : ℝ) (z : ℂ) : J₀ L (down z) = J₀ L z := by
  rw [J₀, J₀, down, show (z - 2*(π:ℂ)*I) / 2 = z/2 - π*I by ring,
    Complex.tanh_sub_pi_mul_I]

theorem J_up (L : ℝ) (z : ℂ) : J₀ L (z + 2*π*I) = J₀ L z := by
  simpa [down] using (J_down L (z + 2*π*I)).symm

theorem J_reflect (L : ℝ) (z : ℂ) : J₀ L (-conj z) = conj (J₀ L z) := by
  rw [J₀, J₀, neg_div, Complex.tanh_neg, map_sub, map_mul, ← Complex.tanh_conj]
  simp [map_ofNat]

theorem P_ne (hc : Certificate L) : P L ≠ conj (P L) := by
  intro he
  have hi := congrArg Complex.im he
  simp [P] at hi
  linarith [hc.Y_range.1]

theorem J_analytic (L : ℝ) (hz : 1 + Complex.exp z ≠ 0) : AnalyticAt ℂ (J₀ L) z := by
  have h : AnalyticAt ℂ (fun u =>
      (P L + conj (P L)*Complex.exp u) / (1 + Complex.exp u)) z := by
    exact (analyticAt_const.add (analyticAt_const.mul analyticAt_cexp)).div
      (analyticAt_const.add analyticAt_cexp) hz
  apply h.congr
  filter_upwards [(continuousAt_const.add Complex.continuous_exp.continuousAt).eventually_ne hz]
    with v hv using (coordinate_eq L hv).symm

theorem J_deriv (L : ℝ) (hz : 1 + Complex.exp z ≠ 0) :
    HasDerivAt (J₀ L) ((conj (P L) - P L)*Complex.exp z / (1 + Complex.exp z)^2) z := by
  have hd := Complex.hasDerivAt_exp z
  have h := ((hd.const_mul (conj (P L))).const_add (P L)).div (hd.const_add 1) hz
  have hc := h.congr_of_eventuallyEq (f₁ := J₀ L) (by
    filter_upwards [(continuousAt_const.add hd.continuousAt).eventually_ne hz]
      with v hv using coordinate_eq L hv)
  convert hc using 1
  all_goals first | rfl | ring

theorem J_regular (hc : Certificate L) (hz : 1 + Complex.exp z ≠ 0) :
    deriv (J₀ L) z ≠ 0 := by
  rw [(J_deriv L hz).deriv]
  exact div_ne_zero (mul_ne_zero (sub_ne_zero.mpr (P_ne hc).symm) (Complex.exp_ne_zero _))
    (pow_ne_zero _ hz)

theorem J_eq_iff (hc : Certificate L) (hu : 1 + Complex.exp u ≠ 0)
    (hv : 1 + Complex.exp v ≠ 0) : J₀ L u = J₀ L v ↔ Complex.exp u = Complex.exp v := by
  constructor
  · intro he
    rw [← hc.cross_ratio hu, ← hc.cross_ratio hv, he]
  intro he
  rw [coordinate_eq _ hu, coordinate_eq _ hv, he]

theorem J_ne_ends (hc : Certificate L) (hz : 1 + Complex.exp z ≠ 0) :
    J₀ L z ≠ P L ∧ J₀ L z ≠ conj (P L) := by
  have he := hc.cross_ratio hz
  constructor <;> intro h <;> rw [h] at he <;>
    simp [eq_comm, Complex.exp_ne_zero] at he

theorem J_inverse (hc : Certificate L) (hq : z ≠ conj (P L))
    (he : Complex.exp u = (P L - z)/(z - conj (P L))) :
    1 + Complex.exp u ≠ 0 ∧ J₀ L u = z := by
  have hn := sub_ne_zero.mpr hq
  have ht : 1 + Complex.exp u = (P L - conj (P L))/(z - conj (P L)) := by
    rw [he]
    field_simp
    ring
  have hs : 1 + Complex.exp u ≠ 0 := ht.trans_ne (div_ne_zero (sub_ne_zero.mpr (P_ne hc)) hn)
  refine ⟨hs, ?_⟩
  rw [coordinate_eq L hs, div_eq_iff hs, he]
  field_simp
  ring

variable {α : Type*} {l : Filter α} {f : α → ℂ}

theorem J_left (L : ℝ) (ht : Tendsto (fun x => (f x).re) l atBot) :
    Tendsto (fun x => J₀ L (f x)) l (𝓝 (P L)) := by
  have h : Tendsto (fun x => Complex.exp (f x)) l (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simpa only [Complex.norm_exp] using! Real.tendsto_exp_atBot.comp ht
  have hlim := ((h.const_mul (conj (P L))).const_add (P L)).div (h.const_add 1) (by simp)
  rw [mul_zero, add_zero, add_zero, div_one] at hlim
  apply hlim.congr'
  filter_upwards [(h.const_add 1).eventually_ne (show (1:ℂ)+0 ≠ 0 by simp)] with x hx using
    (coordinate_eq _ hx).symm

theorem J_right (L : ℝ) (ht : Tendsto (fun x => (f x).re) l atTop) :
    Tendsto (fun x => J₀ L (f x)) l (𝓝 (conj (P L))) := by
  have h : Tendsto (fun x => (-conj (f x)).re) l atBot := by
    simpa only [Complex.neg_re, Complex.conj_re, Function.comp_def] using!
      tendsto_neg_atTop_atBot.comp ht
  simpa [Function.comp_def, J_reflect] using!
    Complex.continuous_conj.continuousAt.tendsto.comp (J_left L h)

namespace Ordered
variable (g : Ordered L T σ)
include g

theorem J_inj : InjOn (J₀ L) (regionU σ T) := by
  intro u hu v hv he
  exact exp_inj_U g.order hu hv ((J_eq_iff g.certificate (g.regularU hu) (g.regularU hv)).mp he)

theorem physical_analytic (hv : v ∈ slab T) (hn : 1 + Complex.exp (σ v) ≠ 0) :
    AnalyticAt ℂ (J₀ L ∘ σ) v :=
  (J_analytic _ hn).comp (g.analytic _ hv)

theorem physical_regular (hv : v ∈ slab T) (hn : 1 + Complex.exp (σ v) ≠ 0) :
    deriv (J₀ L ∘ σ) v ≠ 0 := by
  rw [deriv_comp v (J_analytic L hn).differentiableAt (g.analytic _ hv).differentiableAt]
  exact mul_ne_zero (J_regular g.certificate hn) (g.deriv_ne hv)

end Ordered
end TetrationEnergy.Single.Maps

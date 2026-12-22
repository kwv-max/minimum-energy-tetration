import TetrationEnergy.Single.Geometry.MapsPole

/-! The regularized exterior is holomorphic at every finite disk point
except the two corners. Its exterior derivative is nonvanishing there,
and its boundary values at both corners come from the two ends. -/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Maps
open Set Filter Topology Metric Real Warp
open Complex (I)
open scoped ComplexConjugate
variable {L T : ℝ} {σ χ : ℂ → ℂ} {q v : ℂ}

namespace Ordered
variable (g : Ordered L T σ)
include g

theorem Z_analytic (hq : q ∈ away T) (hn : q ≠ 0) : AnalyticAt ℂ (Z L T σ) q :=
  (g.physical_analytic (slabZ (liftZ_away g.angle hq)) (mt (g.liftZ_pole hq).mp hn)).comp
    (liftZ_analytic g.angle hq)

theorem Z_regular (hq : q ∈ away T) (hn : q ≠ 0) : deriv (Z L T σ) q ≠ 0 := by
  have h := slabZ (liftZ_away g.angle hq)
  have hd := mt (g.liftZ_pole hq).mp hn
  rw [Z, deriv_comp _ (g.physical_analytic h hd).differentiableAt
    (liftZ_analytic g.angle hq).differentiableAt, liftZ_deriv g.angle hq]
  exact mul_ne_zero (g.physical_regular h hd) (neg_ne_zero.mpr (logParam_regular g.angle hq))

theorem U_analytic (hq : q ∈ away T) : AnalyticAt ℂ (U L T σ) q := by
  by_cases hn : q = 0
  · exact hn.symm ▸ g.U_analytic_zero
  exact (analyticAt_id.mul (g.Z_analytic hq hn)).congr
    (g.U_eventually_eq hq hn (mt (g.liftZ_pole hq).mp hn)).symm

theorem U_jac (hq : q ∈ away T) (hn : q ≠ 0) :
    exteriorJac (U L T σ) q = -q^2 * deriv (Z L T σ) q := by
  have he := g.U_eventually_eq hq hn (mt (g.liftZ_pole hq).mp hn)
  have hd := (hasDerivAt_id' q).mul (g.Z_analytic hq hn).differentiableAt.hasDerivAt
  rw [exteriorJac, he.eq_of_nhds, (hd.congr_of_eventuallyEq he).deriv]
  ring

theorem U_regular (hq : q ∈ away T) : exteriorJac (U L T σ) q ≠ 0 := by
  by_cases hn : q = 0
  · rw [hn, exteriorJac, g.U_zero, zero_mul, sub_zero]
    exact Complex.ofReal_ne_zero.mpr g.capacity_pos.ne'
  rw [g.U_jac hq hn]
  exact mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ hn)) (g.Z_regular hq hn)

theorem U_left : Tendsto (U L T σ) (𝓝[away T] (a T)) (𝓝 (U L T σ (a T))) := by
  have h : Tendsto (liftZ T) (𝓝[away T] (a T)) (rightEnd T) := by
    apply tendsto_inf.mpr
    refine ⟨tendsto_comap_iff.mpr ?_, tendsto_principal.mpr ?_⟩
    · simpa [Function.comp_def, liftZ] using! tendsto_neg_atBot_atTop.comp (logParam_left g.angle)
    filter_upwards [self_mem_nhdsWithin] with w hw using slabZ (liftZ_away g.angle hw)
  rw [show U L T σ (a T) = a T * conj (Fixed.P L) by simp [U,fill]]
  have hi : Tendsto (fun q => q) (𝓝[away T] (a T)) (𝓝 (a T)) := nhdsWithin_le_nhds
  apply (hi.mul (J_right L (f := σ ∘ liftZ T) (g.right_re.comp h))).congr'
  filter_upwards [self_mem_nhdsWithin, hi.eventually_ne (a_ne _)]
    with w hw hn using (g.U_chart hw hn).symm

theorem U_right : Tendsto (U L T σ) (𝓝[away T] (b T)) (𝓝 (U L T σ (b T))) := by
  have h : Tendsto (liftZ T) (𝓝[away T] (b T)) (leftEnd T) := by
    apply tendsto_inf.mpr
    refine ⟨tendsto_comap_iff.mpr ?_, tendsto_principal.mpr ?_⟩
    · simpa [Function.comp_def, liftZ] using! tendsto_neg_atTop_atBot.comp (logParam_right g.angle)
    filter_upwards [self_mem_nhdsWithin] with w hw using slabZ (liftZ_away g.angle hw)
  rw [show U L T σ (b T) = b T * Fixed.P L by simp [U,fill,(a_ne_b g.angle).symm]]
  have hi : Tendsto (fun q => q) (𝓝[away T] (b T)) (𝓝 (b T)) := nhdsWithin_le_nhds
  apply (hi.mul (J_left L (f := σ ∘ liftZ T) (g.left_re.comp h))).congr'
  filter_upwards [self_mem_nhdsWithin, hi.eventually_ne (b_ne _)]
    with w hw hn using (g.U_chart hw hn).symm

theorem U_continuous : ContinuousOn (U L T σ) (closedBall (0:ℂ) 1) :=
  continuous_closed g.U_left g.U_right fun _ hw => (g.U_analytic hw).continuousAt

theorem exterior (hv : v ∈ closedFlat T (T+π)) (hn : v ≠ π*I) :
    U L T σ (Contour.outerZ T v) = Contour.outerZ T v * Fixed.J₀ L (σ v) := by
  have hq : Contour.outerZ T v ≠ 0 := by
    intro he
    have h := liftZ_outerZ g.angle hv
    rw [he, liftZ_zero g.angle] at h
    exact hn h.symm
  rw [g.U_chart (outerZ_away g.angle hv) hq, liftZ_outerZ g.angle hv]

theorem stripMaps (hi : ∀ t ∈ Ioc (0:ℝ) 5, σ (χ (Contour.axis t)) = Contour.axis t) :
    Contour.StripMaps L T χ σ (U L T σ) := by
  have hm : ∀ v, Contour.inOuter T v → v ∈ closedFlat T (T+π) := by
    intro v hv
    rw [Contour.inOuter, add_comm π] at hv
    exact Ioo_subset_Icc_self hv
  exact ⟨hi, fun v hv => ⟨(g.analytic _ (slabZ (hm v hv))).differentiableAt,
    g.positive _ (slabZ (hm v hv))⟩, fun v hv => g.exterior (hm v hv)⟩

end Ordered
end TetrationEnergy.Single.Maps

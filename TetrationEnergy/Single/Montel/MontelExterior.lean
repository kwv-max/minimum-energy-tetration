import TetrationEnergy.Single.Montel.MontelRadial

/-!
The exterior coefficient bound from chart geometry. The polynomial
comparison datum has identical endpoint polynomials. On each arc the
squared boundary norm of its reflected field is exactly the corresponding
summand of the trace density. The corner estimate supplies the integrable
radial majorant independently of the degree.
-/
noncomputable section
namespace TetrationEnergy.Single
open Set Filter Topology Metric MeasureTheory Real
variable {T d L κ : ℝ} {X U V W Z : ℂ → ℂ} {z : ℂ} {n : ℕ}

/-- Only the modulus of the exterior square root enters the matching. -/
def ArcMatch (T : ℝ) (W U V : ℂ → ℂ) (z : ℂ) : Prop :=
  U z = z * W (z⁻¹) ∧ ‖V z‖^2 = ‖deriv W (z⁻¹)‖^2 * ‖diskFactor T (z⁻¹)‖

theorem ArcMatch.of_chart {s : ℂ} (hz : ‖z‖ = 1) (he : Z =ᶠ[𝓝 (z⁻¹)] W)
    (hu : U z = z * Z (z⁻¹)) (hv : V z = z * deriv Z (z⁻¹) * s)
    (hs : s ^ 2 = diskFactor T (z⁻¹)) : ArcMatch T W U V z := by
  constructor
  · rwa [he.self_of_nhds] at hu
  · rw [hv, he.deriv_eq, norm_mul, norm_mul, hz, one_mul, mul_pow, ← hs, norm_pow]

theorem ArcMatch.reflected_eq (h : ArcMatch T W U V z) (hz : ‖z‖ = 1) (u : Data n) :
    ‖reflected u U V z‖^2 = ‖pull u.A W (z⁻¹)‖^2 / ‖diskFactor T (z⁻¹)‖ := by
  have hn : z ≠ 0 := norm_ne_zero_iff.mp (hz.trans_ne one_ne_zero)
  rw [Single.reflected_eq u U V hn, h.1, mul_div_cancel_left₀ _ hn,
    norm_div, norm_mul, norm_pow, hz, one_pow, one_mul, div_pow, h.2,
    pull, norm_div, div_pow, div_div]

/-- Geometry in the reflected coordinate z = 1/w. U has no pole at zero;
V absorbs the Jacobian and the exterior square root. -/
structure ExteriorGeometry (L κ T d : ℝ) (X U V : ℂ → ℂ) : Prop where
  exponent : 1/2 ≤ d
  centerU : U 0 = κ
  centerV : V 0 = κ
  continuousU : ContinuousOn U (closedBall (0 : ℂ) 1)
  continuousV : ContinuousOn V (away T)
  diffU : DifferentiableOn ℂ U (ball 0 1)
  diffV : DifferentiableOn ℂ V (ball 0 1)
  nonzero : ∀ z ∈ ball (0 : ℂ) 1, V z ≠ 0
  arcs : ∀ z ∈ sphere (0 : ℂ) 1 \ corners T,
    ArcMatch T X U V z ∨ ArcMatch T (image L X) U V z
  corner : ∀ a ∈ corners T, ∃ C : ℝ, ∀ᶠ z in 𝓝[away T] a,
    ‖(V z)⁻¹‖ ≤ C * ‖diskFactor T z‖ ^ (1/2-d)

private theorem inv_not_corner (hz : z ∉ corners T) : z⁻¹ ∉ corners T := by
  intro hi
  apply hz
  rcases hi with hi | hi
  · right
    change z = circleMap 0 1 (-T)
    rw [← inv_inv z, hi, circleMap_zero_inv, inv_one]
  · left
    change z⁻¹ = circleMap 0 1 (-T) at hi
    rw [← inv_inv z, hi, circleMap_zero_inv, inv_one, neg_neg]

theorem ExteriorGeometry.reciprocal (h : ExteriorGeometry L κ T d X U V)
    (hX : DiskGeometry T d X) (hL : 0 < L) :
    CornerControl T (1/2-d) (fun z => (V z)⁻¹) := by
  refine ⟨h.continuousV.inv₀ ?_, h.corner⟩
  intro z hz
  rcases (mem_closedBall_zero_iff.mp hz.1).lt_or_eq with hi | hi
  · exact h.nonzero _ (mem_ball_zero_iff.mpr hi)
  have hm : z⁻¹ ∈ away T := ⟨mem_closedBall_zero_iff.mpr (by simp [hi]), inv_not_corner hz.2⟩
  have hd := hX.regular _ hm
  have hy : deriv (image L X) (z⁻¹) ≠ 0 := by
    have he := (((hX.analytic _ hm).differentiableAt.hasDerivAt.const_mul (L : ℂ)).cexp).deriv
    unfold image
    rw [he]
    exact mul_ne_zero (Complex.exp_ne_zero _) (mul_ne_zero (Complex.ofReal_ne_zero.mpr hL.ne') hd)
  have hp := diskFactor_pos hm.2
  suffices 0 < ‖V z‖^2 by exact fun he => by simp [he] at this
  rcases h.arcs z ⟨mem_sphere_zero_iff_norm.mpr hi, hz.2⟩ with ha | ha
  · rw [ha.2]
    exact mul_pos (pow_pos (norm_pos_iff.mpr hd) _) hp
  · rw [ha.2]
    exact mul_pos (pow_pos (norm_pos_iff.mpr hy) _) hp

theorem ExteriorGeometry.reflected_control (h : ExteriorGeometry L κ T d X U V)
    (hX : DiskGeometry T d X) (hL : 0 < L) (u : Data n) :
    CornerControl T (1/2-d) (reflected u U V) := by
  let P := fun z : ℂ => z^(n+1) + ∑ j : Fin (n+1),
    (u.coeff j : ℂ) * U z ^ (j.val+1) * z ^ (n-j.val)
  have hc : ContinuousOn P (closedBall (0 : ℂ) 1) := by
    have hu := h.continuousU
    unfold P
    fun_prop
  apply ((h.reciprocal hX hL).continuousOn_mul hc).congr
  exact fun _ _ => div_eq_mul_inv _ _

theorem polyData_B_eq_A (n : ℕ) (L : ℝ) : (polyData n L).B = (polyData n L).A := by
  funext z
  simp [Data.B, polyData, moment]

theorem ExteriorGeometry.boundary_domination (h : ExteriorGeometry L κ T d X U V) (n : ℕ) :
    ∀ᵐ t : ℝ, (radial (polyData n L) U V 1 t)^2 ≤ traceDensity L T X (polyData n L) t := by
  filter_upwards [Contour.circle_away_ae T] with t ht
  have hz : ‖circleMap 0 1 t‖ = 1 := by simp
  rcases h.arcs _ ⟨circleMap_mem_sphere 0 zero_le_one t, ht.2⟩ with hm | hm
  · rw [radial, hm.reflected_eq hz, circleMap_zero_inv, inv_one]
    exact div_le_div_of_nonneg_right (le_add_of_nonneg_right (sq_nonneg _)) (norm_nonneg _)
  · rw [radial, hm.reflected_eq hz, circleMap_zero_inv, inv_one, ← polyData_B_eq_A]
    exact div_le_div_of_nonneg_right (le_add_of_nonneg_left (sq_nonneg _)) (norm_nonneg _)

/-- All radial trace data are supplied by the charts for every degree. -/
theorem ExteriorGeometry.radialTrace (h : ExteriorGeometry L κ T d X U V)
    (hX : DiskGeometry T d X) (hL : 0 < L) : RadialTrace L κ T X U V := by
  refine ⟨h.centerU, h.centerV, h.diffU, h.diffV, h.nonzero, Eventually.of_forall ?_⟩
  intro n
  have hc := h.reflected_control hX hL (polyData n L)
  have hp : -1 < 1/2-d := by linarith [hX.exponent]
  obtain ⟨b, hi, hb⟩ := hc.radial_majorant hX.angle hp (sub_nonpos.mpr h.exponent)
  exact ⟨radial (polyData n L) U V 1, b, hc.boundary_integrable hX.angle hp, hi,
    hX.trace_integrable hL _, h.boundary_domination n, hb, hc.radial_convergence⟩

/-- No degree threshold or leading-coefficient hypothesis is needed. -/
theorem ExteriorGeometry.coefficient_bound (h : ExteriorGeometry L κ T d X U V)
    (hX : DiskGeometry T d X) (hL : 0 < L) (hk : 0 < κ) (n : ℕ) :
    κ^n * |(polyData n L).coeff (Fin.last n)| ≤ traceGauge L T X n (polyData n L) := by
  have hc := h.reflected_control hX hL (polyData n L)
  have hp : -1 < 1/2-d := by linarith [hX.exponent]
  obtain ⟨b, hi, hb⟩ := hc.radial_majorant hX.angle hp (sub_nonpos.mpr h.exponent)
  have hr := radial_limit (polyData n L) h.diffU h.diffV h.nonzero (radial (polyData n L) U V 1)
    b hi hb hc.radial_convergence
  exact (reflected_bound _ hk h.centerU h.centerV h.diffU h.diffV h.nonzero hr).trans
    (mean_le_rms (by positivity) (hc.boundary_integrable hX.angle hp)
      (hX.trace_integrable hL _) (h.boundary_domination n))

end TetrationEnergy.Single

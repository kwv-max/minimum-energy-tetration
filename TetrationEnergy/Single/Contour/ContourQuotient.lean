import TetrationEnergy.Single.Contour.ContourControl

/-!
# Constructing the analytic test from the actual matching condition

The matching jets remove z^(n+1) at the origin. Its boundary modulus is 1,
so the quotient has the same trace estimate as the original difference.
Applying the weighted disk estimate before dividing by the square root
avoids taking a boundary limit of that singular quotient.
-/
noncomputable section
namespace TetrationEnergy.Single.Contour
open MeasureTheory Set Filter Topology Metric Real
open scoped ComplexConjugate
variable {n k : ℕ} {T d L B : ℝ} {X F G Q V : ℂ → ℂ}

theorem disk_quotient (hd : DifferentiableOn ℂ F (ball 0 1))
    (ho : ↑k ≤ analyticOrderAt F 0) :
    ∃ Q : ℂ → ℂ, DifferentiableOn ℂ Q (ball 0 1) ∧ ∀ z : ℂ, z^k * Q z = F z := by
  obtain ⟨g,hg,he⟩ := (natCast_le_analyticOrderAt
    (hd.analyticAt (ball_mem_nhds _ zero_lt_one))).mp ho
  simp only [sub_zero, smul_eq_mul] at he
  let Q := fun z : ℂ => if z = 0 then g 0 else F z / z^k
  have hq : Q =ᶠ[𝓝 0] g := by
    filter_upwards [he] with z hz
    by_cases hn : z = 0
    · simp [Q,hn]
    · simp only [Q,if_neg hn,hz,mul_div_cancel_left₀ _ (pow_ne_zero k hn)]
  refine ⟨Q,?_,?_⟩
  · intro z hz
    apply DifferentiableAt.differentiableWithinAt
    by_cases hn : z = 0
    · subst z
      exact hg.differentiableAt.congr_of_eventuallyEq hq
    apply ((hd.differentiableAt (isOpen_ball.mem_nhds hz)).div
      (differentiableAt_id.pow k) (pow_ne_zero k hn)).congr_of_eventuallyEq
    filter_upwards [continuousAt_id.eventually_ne hn] with w hw
    exact if_neg hw
  · intro z
    by_cases hn : z = 0
    · subst z
      rw [hq.eq_of_nhds]
      exact he.self_of_nhds.symm
    · simp only [Q,if_neg hn,mul_div_cancel₀ _ (pow_ne_zero k hn)]

theorem quotient_density {u : Data n}
    (he : ∀ z : ℂ, z^(n+1) * Q z = (pull u.A X - pull u.B (image L X)) z) (t : ℝ) :
    let w := circleMap 0 1 (-t)
    ‖Q w‖^2 / ‖diskFactor T w‖ ≤ 2 * traceDensity L T X u t := by
  let w := circleMap 0 1 (-t)
  let f := pull u.A X w
  let g := pull u.B (image L X) w
  have hn : ‖Q w‖ = ‖f-g‖ := by
    have h := congrArg norm (he w)
    rw [norm_mul,norm_pow,show ‖w‖ = 1 by simp [w],one_pow,one_mul] at h
    exact h
  change ‖Q w‖^2 / ‖diskFactor T w‖ ≤ 2 * ((‖f‖^2 + ‖g‖^2)/‖diskFactor T w‖)
  rw [hn, ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (norm_nonneg _)
  exact (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le f g) 2).trans
    (by nlinarith [sq_nonneg (‖f‖ - ‖g‖)])

theorem quotient_growth (hX : DiskGeometry T d X) (hL : 0 < L) {u : Data n}
    (hd : DifferentiableOn ℂ Q (ball 0 1)) (hc : CornerControl T (1-d) Q)
    (he : ∀ z : ℂ, z^(n+1) * Q z = (pull u.A X - pull u.B (image L X)) z) :
    DiskGrowth T (Real.sqrt 2 * traceGauge L T X n u) Q := by
  have hi := (hX.trace_integrable hL u).const_mul (2:ℝ)
  have h := (hc.extension (sub_pos.mpr hX.exponent)).growth hd hi
    (Eventually.of_forall (quotient_density (T := T) he))
  rw [intervalIntegral.integral_const_mul, mul_left_comm _ (2:ℝ), Real.sqrt_mul (by norm_num)] at h
  exact h

/-- This expression is analytic even at zero, since Q already has the pole removed. -/
def testFunction (T : ℝ) (Q : ℂ → ℂ) (z : ℂ) : ℂ := mirror Q z / root T z

theorem testFunction_diff (T : ℝ) (hd : DifferentiableOn ℂ Q (ball 0 1)) :
    DifferentiableOn ℂ (testFunction T Q) (ball 0 1) :=
  (mirror_diff hd).div (fun _ hz => (root_diff (ball_subset_away T hz)).differentiableWithinAt)
    (fun z _ => root_ne T z)

theorem testFunction_control (h : CornerControl T (1-d) Q) :
    CornerControl T (1/2-d) (testFunction T Q) := by
  have hh := control_mul (control_mirror h) (control_inv_root T)
  rw [show 1-d + -(1/2) = 1/2-d by ring] at hh
  apply hh.congr
  intro z _
  exact div_eq_mul_inv _ _

theorem testFunction_growth (h : DiskGrowth T B Q) (hB : 0 ≤ B) :
    Growth (testFunction T Q) B := by
  intro z hz
  have hz' : conj z ∈ ball (0:ℂ) 1 := by simpa [mem_ball_zero_iff] using hz
  have hp := diskFactor_pos (ball_subset_away T hz).2
  have hw := h.norm_le hB hz'
  rw [Complex.norm_conj,factor_norm_conj,Real.sqrt_div hp.le] at hw
  rw [testFunction,mirror,norm_div,Complex.norm_conj,root_norm (ball_subset_away T hz)]
  apply (div_le_div_of_nonneg_right hw (by positivity)).trans
  exact le_of_eq (by
    rw [← mul_div_assoc,div_right_comm,mul_div_cancel_right₀ _ (Real.sqrt_pos.2 hp).ne'])

theorem testFunction_eq (T : ℝ)
    (he : ∀ z : ℂ, z^k * Q z = (F-G) z) (z : ℂ) :
    z^k * testFunction T Q z = conj (F (conj z) - G (conj z)) / root T z := by
  rw [testFunction,mirror, ← mul_div_assoc, ← Pi.sub_apply, ← he (conj z)]
  simp

/-- Construct the test from the two pullbacks, with no analytic estimate
on these fields among the hypotheses. -/
theorem exists_test (hX : DiskGeometry T d X) (hd : 1/2 ≤ d)
    (hV : CornerControl T (1/2-d) (fun z => (V z)⁻¹))
    (hL : 0 < L) {u : Data n} (hg : u.Glued L) :
    ∃ A : ℂ → ℂ, Test T V A (Real.sqrt 2 * traceGauge L T X n u) ∧
      CornerControl T (1/2-d) A ∧
      ∀ z : ℂ, z^(n+1) * A z =
        conj (pull u.A X (conj z) - pull u.B (image L X) (conj z)) / root T z := by
  obtain ⟨hf,hh⟩ := (hX.diskTrace hL).fields_differentiable hL u
  have ho : ↑(n+1:ℕ) ≤ analyticOrderAt (pull u.A X - pull u.B (image L X)) 0 := by
    simpa only [one_mul] using (hX.diskTrace hL).scaled_order hL u hg 1
  obtain ⟨Q,hQ,he⟩ := disk_quotient (hf.sub hh) ho
  obtain ⟨hF,hG⟩ := hX.controls hL u
  have hc := control_divide (control_sub hF hG) hQ he
  have hq := testFunction_control hc
  refine ⟨testFunction T Q,?_,hq,testFunction_eq T he⟩
  exact test_of_control hX.angle hq hV (by linarith) (by linarith [hX.exponent])
    (testFunction_diff T hQ) (testFunction_growth (quotient_growth hX hL hQ hc he)
      (by unfold traceGauge; positivity))

end TetrationEnergy.Single.Contour

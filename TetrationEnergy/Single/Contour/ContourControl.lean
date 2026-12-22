import TetrationEnergy.Single.Contour.ContourFactors
import TetrationEnergy.Single.Montel.MontelChart
import Mathlib.Analysis.Calculus.Deriv.Star

/-!
# Corner control under the operations needed by the pairing

For each fixed polynomial, the numerator of the test and the exterior
denominator have complementary half powers. Their product has exponent
1−2d > −1. The constants in this file may depend on the polynomial.
-/
noncomputable section
namespace TetrationEnergy.Single.Contour
open MeasureTheory Real Set Filter Topology Metric
open scoped ComplexConjugate
variable {A F G V : ℂ → ℂ} {T p q K : ℝ} {z : ℂ} {k : ℕ}

theorem control_sub (hF : CornerControl T p F) (hG : CornerControl T p G) :
    CornerControl T p (F-G) := by
  obtain ⟨C,_,hc⟩ := hF.bound
  obtain ⟨D,_,hd⟩ := hG.bound
  refine ⟨hF.1.sub hG.1,fun _ _ => ⟨C+D,?_⟩⟩
  filter_upwards [self_mem_nhdsWithin] with z hz
  rw [Pi.sub_apply,add_mul]
  exact (norm_sub_le _ _).trans (add_le_add (hc z hz) (hd z hz))

theorem control_mul (hF : CornerControl T p F) (hG : CornerControl T q G) :
    CornerControl T (p+q) (fun z => F z * G z) := by
  obtain ⟨C,hC,hc⟩ := hF.bound
  obtain ⟨D,_,hd⟩ := hG.bound
  refine ⟨hF.1.mul hG.1,fun _ _ => ⟨C*D,?_⟩⟩
  filter_upwards [self_mem_nhdsWithin] with z hz
  rw [norm_mul, Real.rpow_add (diskFactor_pos hz.2), mul_mul_mul_comm C D]
  exact mul_le_mul (hc z hz) (hd z hz) (norm_nonneg _) (by positivity)

theorem control_divide (hF : CornerControl T p F)
    (hd : DifferentiableOn ℂ G (ball 0 1))
    (he : ∀ z : ℂ, z^k * G z = F z) : CornerControl T p G := by
  have hq {z : ℂ} (hz : z ≠ 0) : G z = F z / z^k := by
    rw [← he z]
    exact (mul_div_cancel_left₀ _ (pow_ne_zero k hz)).symm
  obtain ⟨C,hC,hc⟩ := hF.bound
  constructor
  · intro z hz
    by_cases hz' : z = 0
    · subst z
      exact (hd.differentiableAt (ball_mem_nhds _ zero_lt_one)).continuousAt.continuousWithinAt
    have ht : G =ᶠ[𝓝 z] (fun w => F w / w^k) := by
      filter_upwards [continuousAt_id.eventually_ne hz'] with w hw
      exact hq hw
    exact ((hF.1 z hz).div (continuousWithinAt_id.pow k) (pow_ne_zero k hz')).congr_of_eventuallyEq
      (ht.filter_mono nhdsWithin_le_nhds) ht.eq_of_nhds
  · intro a ha
    have ha' : ‖a‖ = 1 := by
      rcases ha with rfl|h
      · simp
      · rw [Set.mem_singleton_iff.mp h]
        simp
    have hpos : ∀ᶠ z in 𝓝[away T] a, (1/2:ℝ) < ‖z‖ :=
      (continuous_norm.continuousWithinAt (x := a)).eventually (lt_mem_nhds (by dsimp; rw [ha']; norm_num))
    refine ⟨C / (1/2:ℝ)^k,?_⟩
    filter_upwards [hpos,self_mem_nhdsWithin] with w hw hmem
    have hn : w ≠ 0 := norm_pos_iff.mp (by linarith)
    rw [hq hn,norm_div,norm_pow,div_mul_eq_mul_div]
    exact (div_le_div_of_nonneg_right (hc _ hmem) (by positivity)).trans
      (div_le_div_of_nonneg_left (by positivity) (by positivity)
        (pow_le_pow_left₀ (by norm_num) hw.le _))

def mirror (F : ℂ → ℂ) (z : ℂ) : ℂ := conj (F (conj z))

theorem mirror_diff (h : DifferentiableOn ℂ F (ball 0 1)) :
    DifferentiableOn ℂ (mirror F) (ball 0 1) := by
  intro z hz
  have hz' : conj z ∈ ball (0:ℂ) 1 := by simpa [mem_ball_zero_iff] using hz
  exact (differentiableAt_conj_conj_iff.mpr
    (h.differentiableAt (isOpen_ball.mem_nhds hz'))).differentiableWithinAt

theorem control_mirror (h : CornerControl T p F) : CornerControl T p (mirror F) := by
  obtain ⟨C,_,hc⟩ := h.bound
  have hm : MapsTo (conj : ℂ → ℂ) (away T) (away T) := fun _ hz => conj_away hz
  refine ⟨Complex.continuous_conj.comp_continuousOn
    (h.1.comp Complex.continuous_conj.continuousOn hm),fun _ _ => ⟨C,?_⟩⟩
  filter_upwards [self_mem_nhdsWithin] with z hz
  rw [mirror,Complex.norm_conj]
  simpa only [factor_norm_conj] using hc _ (conj_away hz)

theorem control_inv_root (T : ℝ) : CornerControl T (-(1/2)) (fun z => (root T z)⁻¹) := by
  refine ⟨fun z hz => ((root_diff hz).continuousAt.inv₀ (root_ne _ _)).continuousWithinAt,
    fun _ _ => ⟨1,?_⟩⟩
  filter_upwards [self_mem_nhdsWithin] with z hz
  rw [norm_inv,root_norm hz,Real.sqrt_eq_rpow,Real.rpow_neg (norm_nonneg _),one_mul]

theorem control_shrink (h : CornerControl T p F) (hp : p ≤ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ ρ ∈ Icc (1/2:ℝ) 1, ∀ z ∈ away T, ‖z‖ = 1 →
      ‖F (ρ * z)‖ ≤ C * ‖diskFactor T z‖^p := by
  obtain ⟨C,hC,hb⟩ := h.bound
  refine ⟨C*(1/4:ℝ)^p,by positivity,?_⟩
  intro ρ hρ z hz h1
  rw [mul_assoc]
  exact (hb _ (shrink_away hz hρ)).trans
    (mul_le_mul_of_nonneg_left (power_shrink hz h1 hρ hp) hC.le)

theorem control_limit (h : CornerControl T p F) (hz : z ∈ away T) :
    Tendsto (fun ρ : ℝ => F (ρ*z)) (𝓝[<] (1:ℝ)) (𝓝 (F z)) := by
  apply (h.1 z hz).tendsto.comp (f := fun ρ : ℝ => (ρ:ℂ)*z)
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
  · have hr : Tendsto (fun ρ : ℝ => (ρ:ℂ)) (𝓝[<] (1:ℝ)) (𝓝 1) := by
      simpa using (Complex.continuous_ofReal.continuousWithinAt
        (s := Iio (1:ℝ)) (x := (1:ℝ))).tendsto
    simpa using hr.mul_const z
  · filter_upwards [near_one] with ρ hρ
    exact shrink_away hz (Ico_subset_Icc_self hρ)

/-- A pointwise corner estimate supplies the entire analytic test's
radial domination. -/
theorem test_of_control (hT : T ∈ Ioo (0:ℝ) π) (hA : CornerControl T p A)
    (hV : CornerControl T q (fun z => (V z)⁻¹)) (hp : p ≤ 0) (hq : -1 < p + q)
    (hd : DifferentiableOn ℂ A (ball 0 1)) (hg : Growth A K) :
    Test T V A K := by
  refine ⟨hd,hg,fun t ht => control_limit hA (right_away hT ht),?_⟩
  obtain ⟨C,hC,hc⟩ := control_shrink hA hp
  obtain ⟨D,_,hv⟩ := hV.bound
  have hi := (factor_power_integrable hT hq (-T) T).const_mul (C*D)
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (by linarith [hT.1])] at hi
  refine ⟨_,hi,?_⟩
  filter_upwards [near_one] with ρ hρ
  intro t ht
  have hz := right_away hT ht
  rw [div_eq_mul_inv,norm_mul,Real.rpow_add (diskFactor_pos hz.2),mul_mul_mul_comm C D]
  exact mul_le_mul (hc _ (Ico_subset_Icc_self hρ) _ hz (by simp)) (hv _ hz)
    (norm_nonneg _) (by positivity)

end TetrationEnergy.Single.Contour

import TetrationEnergy.Single.Rate.Reference.CollarTaylor

/-! Entire symmetric interpolation at the two corners, with a norm
estimate for the remainder of the prescribed order. -/

set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Rate.Collar
open Complex Set Filter Topology Metric
open scoped Real ComplexConjugate

structure Model (T : ℝ) (k : ℕ) (J M : ℂ → ℂ) : Prop where
  entire : ∀ z, AnalyticAt ℂ M z
  symmetry : ∀ z, M (conj z) = conj (M z)
  control : CornerControl T 1 M
  estimate : ∃ B : ℝ, 0 < B ∧ ∀ᶠ w in 𝓝 (circleMap 0 1 (-T)),
    ‖J w⁻¹ - M w‖ ≤ B * ‖w - circleMap 0 1 (-T)‖^k

variable {T : ℝ} {P J : ℂ → ℂ}

theorem hermite_control (k : ℕ) (hp : ∀ z, AnalyticAt ℂ P z) :
    CornerControl T 1 (hermite T k P) := by
  have hc : CornerControl T 1 (diskFactor T) := by
    refine ⟨(diskFactor_cont _).continuousOn,fun _ _ => ⟨1,?_⟩⟩
    exact Eventually.of_forall fun _ => by rw [Real.rpow_one,one_mul]
  let G := fun z => (z-circleMap 0 1 T)^k * P (z-circleMap 0 1 (-T)) +
    (z-circleMap 0 1 (-T))^k * Contour.mirror P (z-circleMap 0 1 T)
  have hg : Continuous G := by
    have h₁ : Continuous P := continuous_iff_continuousAt.mpr fun z => (hp z).continuousAt
    have h₂ : Continuous (Contour.mirror P) :=
      continuous_iff_continuousAt.mpr fun _ => (mirror_analytic (hp _)).continuousAt
    unfold G
    fun_prop
  exact (hc.continuousOn_mul hg.continuousOn).congr (fun _ _ => mul_comm _ _)

theorem distinct_corners (hT : T ∈ Ioo (0:ℝ) π) :
    circleMap 0 1 T ≠ circleMap 0 1 (-T) := by
  intro he
  have hi := congrArg im he
  simp only [circleMap_zero_im,Real.sin_neg,one_mul] at hi
  linarith only [hi,Real.sin_pos_of_pos_of_lt_pi hT.1 hT.2]

theorem model_exists (hT : T ∈ Ioo (0:ℝ) π) (k : ℕ)
    (hj : AnalyticAt ℂ J (circleMap 0 1 T)) (h₀ : J (circleMap 0 1 T) = 0) :
    ∃ M, Model T k J M := by
  let a := circleMap 0 1 T
  let b := circleMap 0 1 (-T)
  have he : b⁻¹ = a := by
    unfold b a
    rw [circleMap_zero_inv,inv_one,neg_neg]
  have ha : a ≠ b := distinct_corners hT
  obtain ⟨P,R,hp,hr,hg⟩ := local_interpolant ha (Contour.circle_ne_zero (-T))
    (J := J) (by rwa [he]) (by rwa [he]) k
  refine ⟨hermite T k P,hermite_analytic k hp,hermite_symmetry k P,hermite_control k hp,?_⟩
  let E := fun z => (z-a)^(k+1)*(z-b)*R z - diskFactor T z * Contour.mirror P (z-a)
  have hc : ContinuousAt E b := by
    have h₁ := hr.continuousAt
    have h₂ : Continuous (Contour.mirror P) :=
      continuous_iff_continuousAt.mpr fun _ => (mirror_analytic (hp _)).continuousAt
    unfold E diskFactor
    fun_prop
  refine ⟨‖E b‖ + 1,by positivity,?_⟩
  filter_upwards [hg,hc.norm.eventually (gt_mem_nhds (lt_add_one ‖E b‖))] with z hz hbound
  have herr : J z⁻¹ - hermite T k P z = E z * (z-b)^k := by
    rw [hz]
    unfold E hermite diskFactor
    dsimp only [a,b]
    simp only [pow_succ]
    ring
  rw [herr,norm_mul,norm_pow]
  exact mul_le_mul_of_nonneg_right (le_of_lt hbound) (by positivity)

end TetrationEnergy.Single.Rate.Collar

import TetrationEnergy.Single.Rate.Reference.CollarHermite

/-! Uniform estimates at the right end and the two holomorphic
reflections used to obtain the prescribed boundary values. -/

set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Rate.Collar
open Complex Set Filter Topology Metric Strip
open scoped Real ComplexConjugate

variable {T ν y : ℝ} {k : ℕ} {z : ℂ} {J M : ℂ → ℂ}

def flip (y : ℝ) (z : ℂ) : ℂ := 2*(y:ℂ)*I-z

@[simp] theorem flip_re (y : ℝ) (z : ℂ) : (flip y z).re = -z.re := by simp [flip]

@[simp] theorem flip_im (y : ℝ) (z : ℂ) : (flip y z).im = 2*y-z.im := by simp [flip]

theorem flip_reflect (y : ℝ) (z : ℂ) : flip y (-conj z) = -conj (flip y z) := by
  apply Complex.ext <;> simp

theorem flip_edge (hz : z.im = y) : flip y z = -conj z := by
  apply Complex.ext <;> simp [hz]
  ring

theorem chi_flip (T : ℝ) (hy : y = 0 ∨ y = π) (z : ℂ) :
    chi T (flip y z) = (chi T z)⁻¹ := by
  have h₀ : exp (2*(y:ℂ)*I) = 1 := by
    rcases hy with rfl|rfl
    · simp
    exact exp_two_pi_mul_I
  let a := circleMap 0 1 T
  have hn := exp_ne_zero z
  have h₁ : a - 1 / exp z = -(1 - a*exp z) / exp z := by field_simp;ring
  have h₂ : 1 - a*(1 / exp z) = -(a-exp z) / exp z := by field_simp;ring
  rw [chi,flip,exp_sub,h₀,h₁,h₂,div_div_div_cancel_right₀ hn,neg_div_neg_eq,chi,inv_div]

theorem corner_distance (hT : T ∈ Ioo (0:ℝ) π) (hz : z ∈ closedStrip)
    (hx : Real.log 2 ≤ z.re) :
    ‖chi T z - circleMap 0 1 (-T)‖ ≤ 4 * Real.exp (-z.re) := by
  let a := circleMap 0 1 T
  let b := circleMap 0 1 (-T)
  let q := 1-a*exp z
  have he : (chi T z-b)*q = a-b := by
    have hh : chi T z*q = a-exp z := div_mul_cancel₀ _ (chi_den_ne hT hz)
    have h : a*b = 1 := Contour.circle_mul_neg T
    rw [sub_mul,hh]
    unfold q
    linear_combination exp z * h
  have hu : ‖a-b‖ ≤ 2 := by
    simpa only [show ‖a‖ = 1 by simp [a],show ‖b‖ = 1 by simp [b],one_add_one_eq_two]
      using norm_sub_le a b
  have hs : 2 ≤ Real.exp z.re := by
    simpa only [Real.exp_log (by norm_num : (0:ℝ)<2)] using Real.exp_le_exp.mpr hx
  have hd : Real.exp z.re ≤ 2*‖q‖ := by
    have hl := norm_le_norm_sub_add (a*exp z) 1
    rw [norm_sub_rev,norm_mul,norm_exp,show ‖a‖ = 1 by simp [a],norm_one,one_mul] at hl
    unfold q
    linarith only [hs,hl]
  rw [Real.exp_neg,← div_eq_mul_inv,le_div_iff₀ (Real.exp_pos _)]
  apply (mul_le_mul_of_nonneg_left hd (norm_nonneg _)).trans
  rw [mul_left_comm,← norm_mul,he]
  linarith only [hu]

theorem Model.right (m : Model T k J M) (hT : T ∈ Ioo (0:ℝ) π) (hk : ν ≤ k) :
    ∃ B R : ℝ, 0 < B ∧ 0 < R ∧ ∀ z ∈ closedStrip, R ≤ z.re →
      ‖J (chi T z)⁻¹ - M (chi T z)‖ ≤ B * Real.exp (-ν * z.re) := by
  obtain ⟨B,hB,hb⟩ := m.estimate
  obtain ⟨ε,hε,he⟩ := Metric.mem_nhds_iff.mp hb
  have ht : Tendsto (fun x : ℝ => 4 * Real.exp (-x)) atTop (𝓝 0) := by
    simpa only [mul_zero] using Real.tendsto_exp_neg_atTop_nhds_zero.const_mul 4
  obtain ⟨R,hR⟩ := eventually_atTop.mp (ht.eventually (gt_mem_nhds hε))
  refine ⟨B*4^k,max 1 (max R (Real.log 2)),by positivity,lt_max_of_lt_left zero_lt_one,
    fun z hz hx => ?_⟩
  obtain ⟨hx₀,hx⟩ := max_le_iff.mp hx
  have hd := corner_distance hT hz (max_le_iff.mp hx).2
  have he' : chi T z ∈ ball (circleMap 0 1 (-T)) ε := by
    rw [mem_ball,dist_eq_norm]
    exact hd.trans_lt (hR _ (max_le_iff.mp hx).1)
  apply (he he').trans
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hd k) hB.le).trans
  rw [mul_pow,← Real.exp_nat_mul,← mul_assoc]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (by linarith only [mul_le_mul_of_nonneg_right hk (zero_le_one.trans hx₀)])) (by positivity)

end TetrationEnergy.Single.Rate.Collar

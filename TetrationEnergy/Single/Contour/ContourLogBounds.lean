import TetrationEnergy.Single.Contour.ContourConformal

/-!
# Bounds on the derivatives of χ from Re log χ′

The strip estimate uses the conformal radius instead of the radius
of a disk contained in the strip. It applies on the whole line Im z=π.
-/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Contour
open Set Filter Metric Topology Real Fixed Warp
variable {L t ω c M R S : ℝ} {F χ : ℂ → ℂ}

theorem axis_flat (h : Certificate L) (t : ℝ) : axis t ∈ flat (θ L) (2*π) := by
  have ht : (axis t).im = π := by simp [axis]
  exact ⟨by rw [ht];linarith only [h.theta.2,pi_gt_three],by rw [ht];linarith only [pi_pos]⟩

theorem disk_real_derivs (hf : AnalyticOnNhd ℂ F (ball 0 1))
    (hb : ∀ z ∈ ball (0:ℂ) 1, |(F z).re-c| ≤ ω) :
    ‖deriv F 0‖ ≤ 4/π*ω ∧ ‖deriv (deriv F) 0‖ ≤ 8/π*ω := by
  have he := real_part_derivs (f := fun z => F z - (c:ℂ))
    (fun _ hz => (hf _ hz).sub analyticAt_const) (ω := ω) (fun z hz => by
      rw [Complex.sub_re,Complex.ofReal_re]; exact hb z hz)
  rwa [deriv_sub_const_fun] at he

theorem strip_real_derivs (h : Certificate L)
    (hf : AnalyticOnNhd ℂ F (flat (θ L) (2*π)))
    (hb : ∀ z ∈ flat (θ L) (2*π), |(F z).re-c| ≤ ω) (t : ℝ) :
    ‖deriv F (axis t)‖ * radius L ≤ 4/π*ω ∧
    ‖deriv (deriv F) (axis t)‖ * (radius L)^2 ≤
      8/π*ω + (4/π*ω)*(2*sin (tilt L)) := by
  have ha : AnalyticOnNhd ℂ (F ∘ stripDisk L t) (ball 0 1) :=
    fun z hz => (hf _ (stripDisk_maps h t hz)).comp (stripDisk_analytic h t z hz)
  obtain ⟨h₁,h₂⟩ := disk_real_derivs ha (c := c)
    (fun z hz => hb _ (stripDisk_maps h t hz))
  have h₀ : (0:ℂ) ∈ ball 0 1 := mem_ball_self zero_lt_one
  have hF := hf _ (stripDisk_maps h t h₀)
  have hσ := stripDisk_analytic h t 0 h₀
  rw [(hF.differentiableAt.hasDerivAt.comp 0 hσ.differentiableAt.hasDerivAt).deriv,
    norm_mul,stripDisk_zero h,stripDisk_first h] at h₁
  rw [second_comp hF hσ,stripDisk_zero h] at h₂
  refine ⟨h₁,?_⟩
  have hh := norm_sub_le
    (deriv (deriv F) (axis t) * deriv (stripDisk L t) 0 ^ 2 +
      deriv F (axis t) * deriv (deriv (stripDisk L t)) 0)
    (deriv F (axis t) * deriv (deriv (stripDisk L t)) 0)
  apply (le_trans _ (add_le_add h₂ (mul_le_mul_of_nonneg_right h₁
    (mul_nonneg zero_le_two (tilt_sin h).le))))
  rw [add_sub_cancel_right,norm_mul,norm_pow,stripDisk_first h,
    norm_mul (deriv F (axis t)),stripDisk_second h,← mul_assoc ‖deriv F (axis t)‖] at hh
  exact hh

theorem log_derivs {z : ℂ} (hf : AnalyticAt ℂ F z)
    (hd : deriv χ =ᶠ[𝓝 z] Complex.exp ∘ F) :
    deriv (deriv χ) z = deriv χ z * deriv F z ∧
    deriv (deriv (deriv χ)) z = deriv χ z * (deriv (deriv F) z + deriv F z ^ 2) := by
  have he : AnalyticAt ℂ Complex.exp (F z) := by fun_prop
  constructor
  · rw [hd.deriv_eq,(he.differentiableAt.hasDerivAt.comp z hf.differentiableAt.hasDerivAt).deriv,
      Complex.deriv_exp,hd.eq_of_nhds]
    rfl
  · rw [hd.deriv.deriv_eq,second_comp he hf,Complex.deriv_exp,Complex.deriv_exp,hd.eq_of_nhds,
      Function.comp_apply]
    ring

/-- A13 and the chain rule yield A15. The scalar estimates for the
conformal radius and the derivative on the middle line are separate. -/
theorem strip_bounds (h : Certificate L)
    (hf : AnalyticOnNhd ℂ F (flat (θ L) (2*π)))
    (hb : ∀ z ∈ flat (θ L) (2*π), |(F z).re-c| ≤ ω)
    (hd : ∀ z ∈ flat (θ L) (2*π), deriv χ z = Complex.exp (F z))
    (hM : ‖deriv χ (axis t)‖ ≤ M) (hR : 0 < R) (hr : R ≤ radius L)
    (hs : sin (tilt L) ≤ S) :
    ‖deriv (deriv χ) (axis t)‖ ≤ M * (4/π*ω) / R ∧
    ‖deriv (deriv (deriv χ)) (axis t)‖ ≤
      M * (8/π*ω + (4/π*ω)*(2*S) + (4/π*ω)^2) / R^2 := by
  have ha := axis_flat h t
  have he : deriv χ =ᶠ[𝓝 (axis t)] Complex.exp ∘ F :=
    mem_of_superset ((flat_open _ _).mem_nhds ha) fun z hz => hd z hz
  obtain ⟨he₁,he₂⟩ := log_derivs (hf _ ha) he
  obtain ⟨h₁,h₂⟩ := strip_real_derivs h hf hb t
  have hM' := (norm_nonneg _).trans hM
  have hp := (mul_le_mul_of_nonneg_left hr (norm_nonneg _)).trans h₁
  have hq := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hR.le hr 2) (norm_nonneg _)).trans h₂
  have hk := (mul_nonneg (norm_nonneg _) hR.le).trans hp
  rw [he₁,he₂,norm_mul,norm_mul]
  constructor
  · rw [le_div_iff₀ hR,mul_assoc]
    exact mul_le_mul hM hp (by positivity) hM'
  · apply (mul_le_mul hM (norm_add_le _ _) (norm_nonneg _) hM').trans
    rw [norm_pow,le_div_iff₀ (sq_pos_of_pos hR),mul_assoc,add_mul,← mul_pow]
    exact mul_le_mul_of_nonneg_left
      (add_le_add (hq.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hs zero_le_two) hk)))
        (pow_le_pow_left₀ (by positivity) hp 2)) hM'

end TetrationEnergy.Single.Contour

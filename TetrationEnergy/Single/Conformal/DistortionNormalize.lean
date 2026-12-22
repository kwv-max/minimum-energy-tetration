import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Selecting a point of large logarithmic derivative and rescaling there.
The scale leaves room for a large disk, on which the logarithmic derivative
of the rescaled map is bounded. The Schwarz lemma then controls its variation
on the much smaller disk where injectivity will be tested. -/

set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Orbit
open Set Metric

variable {x : ℂ} {r : ℝ}

private theorem disk_select {h : ℂ → ℂ} (hc : Continuous h) (hr : 0 < r)
    (hb : (10:ℝ)^16 < ‖h x‖ * r) :
    ∃ w : ℂ, h w ≠ 0 ∧ ∀ z : ℂ, ‖z‖ < (10:ℝ)^14 →
      w + z / h w ∈ ball x r ∧ ‖h (w + z / h w)‖ ≤ 2 * ‖h w‖ := by
  let m (y : ℂ) := ‖h y‖ * (r - dist y x)
  have hm : Continuous m :=
    hc.norm.mul (continuous_const.sub (continuous_id.dist continuous_const))
  obtain ⟨w,hw,hmax⟩ := (isCompact_closedBall x r).exists_isMaxOn
    ⟨x,mem_closedBall_self hr.le⟩ hm.continuousOn
  have hlarge : (10:ℝ)^16 < ‖h w‖ * (r - dist w x) := by
    apply lt_of_lt_of_le _ (hmax (mem_closedBall_self hr.le))
    simpa only [m,dist_self,sub_zero] using hb
  have hpos : 0 < ‖h w‖ * (r - dist w x) := (by norm_num : (0:ℝ) < 10^16).trans hlarge
  have hgap : 0 < r - dist w x :=
    pos_of_mul_pos_right hpos (norm_nonneg (h w))
  have ha := pos_of_mul_pos_left hpos hgap.le
  refine ⟨w,norm_pos_iff.mp ha,?_⟩
  intro z hz
  let y := w + z / h w
  have hy : dist y w < (r - dist w x) / 2 := by
    rw [dist_eq_norm,show y - w = z / h w by simp [y],norm_div]
    apply (div_lt_iff₀ ha).mpr
    linarith only [hz,hlarge]
  have hy' : (r - dist w x) / 2 < r - dist y x := by
    linarith only [dist_triangle y w x,hy]
  have hmem : y ∈ ball x r := mem_ball.mpr (by linarith only [hgap,hy'])
  refine ⟨hmem,?_⟩
  have hle : ‖h y‖ * (r - dist y x) ≤ ‖h w‖ * (r - dist w x) :=
    hmax (ball_subset_closedBall hmem)
  change ‖h y‖ ≤ 2 * ‖h w‖
  apply le_of_mul_le_mul_right _ hgap
  linarith only [hle,mul_le_mul_of_nonneg_left hy'.le (norm_nonneg (h y))]

private theorem disk_schwarz {H : ℂ → ℂ} (hd : Differentiable ℂ H) (he : H 0 = 1)
    (hb : ∀ z, ‖z‖ < (10:ℝ)^14 → ‖H z‖ ≤ 2) :
    ∀ z ∈ closedBall (0:ℂ) 8, ‖H z - 1‖ ≤ (1:ℝ)/10^10 := by
  have hm : MapsTo H (ball 0 (10^14)) (closedBall (H 0) 3) := by
    intro z hz
    rw [mem_ball,dist_zero_right] at hz
    rw [mem_closedBall,dist_eq_norm,he]
    exact (norm_sub_le _ _).trans (by rw [norm_one]; linarith only [hb z hz])
  intro z hz
  rw [mem_closedBall] at hz
  have hm' : z ∈ ball (0:ℂ) (10^14) := mem_ball.mpr (hz.trans_lt (by norm_num))
  have ht := Complex.dist_le_div_mul_dist_of_mapsTo_ball hd.differentiableOn hm hm'
  rw [he,dist_eq_norm] at ht
  exact ht.trans (by linarith only [hz])

/-- A counterexample to the distortion bound gives a normalized univalent
map whose derivative solves an equation with nearly constant coefficient. -/
theorem disk_normalization {F : ℂ → ℂ} (hf : Differentiable ℂ F)
    (hn : ∀ z, deriv F z ≠ 0) (hr : 0 < r) (hi : InjOn F (ball x r))
    (hb : (10:ℝ)^16 < ‖deriv (deriv F) x / deriv F x‖ * r) :
    ∃ f H : ℂ → ℂ, Differentiable ℂ f ∧ f 0 = 0 ∧ deriv f 0 = 1 ∧
      (∀ z, deriv (deriv f) z = H z * deriv f z) ∧
      (∀ z ∈ closedBall (0:ℂ) 8, ‖H z - 1‖ ≤ (1:ℝ)/10^10) ∧
      InjOn f (ball 0 10) := by
  let h := fun z => deriv (deriv F) z / deriv F z
  have hD : Differentiable ℂ h := hf.deriv.deriv.div hf.deriv hn
  obtain ⟨w,ha,hbound⟩ := disk_select hD.continuous hr hb
  let A (z : ℂ) := w + z / h w
  let f (z : ℂ) := (F (A z) - F w) * h w / deriv F w
  let H (z : ℂ) := h (A z) / h w
  have hA (z : ℂ) : HasDerivAt A (1 / h w) z :=
    ((hasDerivAt_id' z).div_const (h w)).const_add w
  have hA₀ : A 0 = w := by simp [A]
  have hd (z : ℂ) : HasDerivAt f (deriv F (A z) / deriv F w) z := by
    refine (((((hf (A z)).hasDerivAt.comp z (hA z)).sub_const (F w)).mul_const
      (h w)).div_const (deriv F w)).congr_deriv ?_
    field_simp
  have hd' : deriv f = fun z => deriv F (A z) / deriv F w := funext fun z => (hd z).deriv
  refine ⟨f,H,fun z => (hd z).differentiableAt,?_,?_,?_,?_,?_⟩
  · simp [f,hA₀]
  · rw [(hd 0).deriv,hA₀,div_self (hn w)]
  · intro z
    rw [hd']
    refine (((hf.deriv (A z)).hasDerivAt.comp z (hA z)).div_const (deriv F w)).deriv.trans ?_
    change _ = (deriv (deriv F) (A z) / deriv F (A z) / h w) * (deriv F (A z) / deriv F w)
    field_simp [hn]
  · have hH : Differentiable ℂ H :=
      (hD.comp (fun z => (hA z).differentiableAt)).div_const _
    apply disk_schwarz hH
    · rw [show H 0 = h (A 0) / h w by rfl,hA₀,div_self ha]
    · intro z hz
      rw [show H z = h (A z) / h w by rfl,norm_div]
      exact (div_le_iff₀ (norm_pos_iff.mpr ha)).mpr (hbound z hz).2
  · have hm : MapsTo A (ball 0 10) (ball x r) := by
      intro z hz
      rw [mem_ball,dist_zero_right] at hz
      exact (hbound z (hz.trans (by norm_num))).1
    intro u hu v hv he
    have he' := sub_left_inj.mp (mul_right_cancel₀ ha ((div_left_inj' (hn w)).mp he))
    exact (div_left_inj' ha).mp (add_left_cancel (hi (hm hu) (hm hv) he'))

end TetrationEnergy.Single.Orbit


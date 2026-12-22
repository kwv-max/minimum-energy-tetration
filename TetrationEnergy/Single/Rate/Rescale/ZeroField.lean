import TetrationEnergy.Single.Rate.Basic

/-! Rigidity of a normalized first variation on the disk. -/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Rate
open Set Metric

variable {L κ T d u δ : ℝ} {X U W f K : ℂ → ℂ} {D : ℝ → ℝ}

/-- The quotient growth bound excludes both positive and negative Laurent modes. -/
theorem constant_of_weight {g : ℂ → ℂ} {M : ℝ} (hM : 0 < M)
    (h0 : g 0 = 0) (hd : DifferentiableOn ℂ g (univ \ {0}))
    (hb : ∀ z : ℂ, z ≠ 0 → ‖g z‖^2 * weight z ≤ M^2)
    (x y : ℂ) (hx : x ≠ 0) (hy : y ≠ 0) : g x = g y := by
  apply (div_left_inj' (Complex.ofReal_ne_zero.mpr hM.ne')).mp
  refine Vertical.cylinder_const (f := fun z => g z / M) (by simp [h0])
    (hd.div_const _) ?_ ?_ x y hx hy
  · intro z hz hz'
    have hw : weight z = ‖z‖ :=
      min_eq_left (hz'.trans ((one_le_inv₀ (norm_pos_iff.mpr hz)).mpr hz'))
    have hs := hb z hz
    rw [hw] at hs
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hM, div_pow,
      div_mul_eq_mul_div, div_le_iff₀ (by positivity), one_mul]
    exact hs
  · intro z hz
    have hs := hb z (norm_pos_iff.mp (zero_lt_one.trans_le hz))
    have hw : weight z = ‖z‖⁻¹ := min_eq_right ((inv_le_one_of_one_le₀ hz).trans hz)
    rw [hw, ← div_eq_mul_inv, div_le_iff₀ (by linarith)] at hs
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hM, div_pow,
      div_le_iff₀ (by positivity), mul_comm]
    exact hs

/-- A compatible field of disk growth which vanishes at the center vanishes
everywhere. No reality or boundary regularity is required. -/
theorem orbit_zero_field (ho : OrbitCover L T X W) (hL : 0 < L)
    (hx : Regular X) (hx0 : X 0 = 0)
    (hg : ∃ B > (0 : ℝ), DiskGrowth T B f)
    (hk : field L X K) (hz : K 0 = 0)
    (hl : ∀ w ∈ disk, K (X w) = f w * deriv X w)
    (hr : ∀ w ∈ disk, K (image L X w) = f w * deriv (image L X) w) :
    ∀ w ∈ disk, f w = 0 := by
  obtain ⟨_, _, hb⟩ := hg
  obtain ⟨g, h0, hd, he⟩ := ho.quotient hL hx hk
  obtain ⟨M, hM, hbound⟩ := ho.growth hb hl hr he
  have hc : (0 : ℂ) ∈ region L X := Or.inl ⟨0, mem_ball_self zero_lt_one, hx0⟩
  intro w hw
  have hp : X w ∈ region L X := Or.inl (mem_image_of_mem _ hw)
  have hn : logSpeed W (X w) ≠ 0 := div_ne_zero (ho.reg _ hp) (ho.ne _ hp)
  have hh := constant_of_weight hM h0 hd hbound _ _ (ho.ne _ hp) (ho.ne _ hc)
  rw [he _ hp, he _ hc, hz, mul_zero, hl w hw] at hh
  exact (mul_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left hn)).resolve_right (hx.2 w hw)

/-- The vanishing criterion in the notation of the compactness theorem. -/
theorem zero_field (h : Atlas L κ T d u δ X U W D) (hL : 0 < L)
    (_hU : u ∈ Icc 0.295 0.52) (_hD : δ ∈ Icc 1.28 1.68)
    (_hf : AnalyticOnNhd ℂ f disk) (hg : ∃ B > (0 : ℝ), DiskGrowth T B f)
    (hk : field L X K) (hz : K 0 = 0)
    (hl : ∀ w ∈ disk, K (X w) = f w * deriv X w)
    (hr : ∀ w ∈ disk, K (image L X w) = f w * deriv (image L X) w) :
    ∀ w ∈ disk, f w = 0 := by
  have ht := h.inside.diskTrace hL
  exact orbit_zero_field h.quotient hL ⟨ht.1, ht.2.2.1⟩ h.inside.center hg hk hz hl hr

end TetrationEnergy.Single.Rate

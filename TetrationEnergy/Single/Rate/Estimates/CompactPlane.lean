import TetrationEnergy.Single.Rate.Estimates.CompactRemainder

/-!
# Transport and identification of limits of the differences

The same physical field H occurs on both charts. Its contribution
cancels exactly in the overlap. A vanishing value at the origin then
forces the transported limit to vanish on the whole physical region.
-/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Rate
open Set Filter Topology Metric
variable {L T d κ B : ℝ} {X H S W F G : ℂ → ℂ}

/-- A common disk limit gives a single physical field, with convergence
on the opposite part of the tube as well as on each chart image. -/
theorem plane_field (hκ : 1 < κ) (hL : 0 < L) (hx : Regular X)
    (hs : Profile L T d X H S) (ho : X '' disk ∩ image L X '' disk ⊆ tube κ)
    {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) {v : ∀ i, Data (φ i)}
    {c : ℕ → ℝ} (hc : ∀ i, 0 < c i) (hb : TailBound κ v c)
    (ha : TendstoLocallyUniformlyOn (fun i w => (c i:ℂ)*first X S (v i) w) F atTop disk)
    (hb' : TendstoLocallyUniformlyOn (fun i w => (c i:ℂ)*second L X S (v i) w) F atTop disk) :
    ∃ G, field L X G ∧
      (∀ w ∈ disk, G (X w) = F w * deriv X w) ∧
      (∀ w ∈ disk, G (image L X w) = F w * deriv (image L X) w) ∧
      TendstoLocallyUniformlyOn (fun i z => (c i:ℂ)*((v i).A z - H z))
        G atTop (X '' disk ∪ (image L X '' disk ∩ tube κ)) ∧
      TendstoLocallyUniformlyOn (fun i z => (c i:ℂ)*((v i).B z - H z))
        G atTop (image L X '' disk ∪ (X '' disk ∩ tube κ)) := by
  have hy := hx.exp_image hL
  obtain ⟨f,hf,hf'⟩ := transport_disk (P := fun i z => (v i).A z - H z) (c := c) hx
    (ha.congr (by
      intro i w hw
      simp only [first,Pi.sub_apply,hs.left hw,pull,sub_div]))
  obtain ⟨g,hg,hg'⟩ := transport_disk (P := fun i z => (v i).B z - H z) (c := c) hy
    (hb'.congr (by
      intro i w hw
      simp only [second,Pi.sub_apply,hs.right hw,pull,sub_div]))
  obtain ⟨G,h₁,h₂,h₃,h₄⟩ := patch_limits hx.open_image hy.open_image ho hf' hg'
    ((rem_plane_limit hκ hφ hc hb).congr (by
      intro i z _
      simp only [Pi.sub_apply,mul_sub,sub_sub_sub_cancel_right]))
  have e₁ := fun w (hw : w ∈ disk) => (h₁ (mem_image_of_mem X hw)).trans (hf w hw)
  have e₂ := fun w (hw : w ∈ disk) => (h₂ (mem_image_of_mem (image L X) hw)).trans (hg w hw)
  refine ⟨G,field_of_disk hx ?_ e₁ e₂,e₁,e₂,h₃,h₄⟩
  have df : DifferentiableOn ℂ f (X '' disk) := by
    apply hf'.differentiableOn _ hx.open_image
    apply Eventually.of_forall
    intro i
    have hA : Differentiable ℂ (v i).A := by unfold Data.A; fun_prop
    exact (differentiableOn_const _).mul
      (hA.differentiableOn.sub (hs.physical.1.mono subset_union_left))
  have dg : DifferentiableOn ℂ g (image L X '' disk) := by
    apply hg'.differentiableOn _ hy.open_image
    apply Eventually.of_forall
    intro i
    have hB : Differentiable ℂ (v i).B := by unfold Data.B Data.A; fun_prop
    exact (differentiableOn_const _).mul
      (hB.differentiableOn.sub (hs.physical.1.mono subset_union_right))
  intro z hz
  rcases hz with hz|hz
  · exact ((df.congr h₁).differentiableAt (hx.open_image.mem_nhds hz)).differentiableWithinAt
  · exact ((dg.congr h₂).differentiableAt (hy.open_image.mem_nhds hz)).differentiableWithinAt

theorem cylinder_const_of_growth {M : ℝ} (hm : 0 < M) {f : ℂ → ℂ} (h₀ : f 0 = 0)
    (hd : DifferentiableOn ℂ f (univ \ {0}))
    (hb : ∀ y : ℂ, y ≠ 0 → ‖f y‖^2 * weight y ≤ M^2)
    {z w : ℂ} (hz : z ≠ 0) (hw : w ≠ 0) : f z = f w := by
  have hM : (M:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hm.ne'
  apply (div_left_inj' hM).mp
  refine Vertical.cylinder_const (f := fun y => f y / M) (by simp [h₀])
    (hd.div_const _) ?_ ?_ z w hz hw
  · intro y hy hy'
    have hs := hb y hy
    have h : weight y = ‖y‖ := min_eq_left (hy'.trans ((one_le_inv₀ (norm_pos_iff.mpr hy)).mpr hy'))
    rw [h] at hs
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hm,div_pow,
      div_mul_eq_mul_div,div_le_iff₀ (by positivity),one_mul]
    exact hs
  intro y hy
  have hs := hb y (norm_pos_iff.mp (zero_lt_one.trans_le hy))
  have h : weight y = ‖y‖⁻¹ := min_eq_right ((inv_le_one_of_one_le₀ hy).trans hy)
  rw [h,← div_eq_mul_inv,div_le_iff₀ (by linarith)] at hs
  rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hm,div_pow,
    div_le_iff₀ (by positivity),mul_comm]
  exact hs

theorem zero_of_disk_growth (ho : OrbitCover L T X W) (hL : 0 < L) (hx : Regular X)
    (hx₀ : X 0 = 0) (hg : field L X G) (hf : DiskGrowth T B F)
    (ha : ∀ w ∈ disk, G (X w) = F w * deriv X w)
    (hb : ∀ w ∈ disk, G (image L X w) = F w * deriv (image L X) w)
    (h₀ : G 0 = 0) : EqOn G 0 (region L X) := by
  obtain ⟨f,hf₀,hd,hq⟩ := ho.quotient hL hx hg
  obtain ⟨M,hm,hM⟩ := ho.growth hf ha hb hq
  have hz : (0:ℂ) ∈ region L X := Or.inl ⟨0,mem_ball_self zero_lt_one,hx₀⟩
  intro y hy
  have hc := cylinder_const_of_growth hm hf₀ hd hM (ho.ne y hy) (ho.ne _ hz)
  rw [hq y hy,hq _ hz,h₀,mul_zero] at hc
  exact (mul_eq_zero.mp hc).resolve_left (div_ne_zero (ho.reg _ hy) (ho.ne _ hy))

end TetrationEnergy.Single.Rate

import TetrationEnergy.Single.Rate.Fourier.MomentGeometry

/-! Cauchy transport across a finite collar. The constants controlling the
vertical sides may depend on the test. They disappear before taking the
uniform bound on the inner horizontal side. -/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Rate
open Set Filter Topology Real MeasureTheory Metric Strip
open Complex (I)
open scoped ComplexConjugate
variable {T d ν a b y c K : ℝ} {S M E A : ℂ → ℂ}

private theorem shift_integral {F : ℂ → ℂ} (hab : a < b) (hν : 0 < ν)
    (hc : ContinuousOn F (collar a b))
    (hd : DifferentiableOn ℂ F {z | z.im ∈ Ioo a b})
    (he : ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ collar a b, ‖F z‖ ≤ C * exp (-ν * |z.re|)) :
    (∫ x, Strip.trace F a x) = ∫ x, Strip.trace F b x := by
  let u : ℝ := (b-a)/π
  let P (z : ℂ) := (u:ℂ)*z + (a:ℂ)*I
  have hu : 0 < u := div_pos (sub_pos.mpr hab) pi_pos
  have hm : u*π = b-a := div_mul_cancel₀ _ pi_ne_zero
  have hr (z : ℂ) : (P z).re = u*z.re := by simp [P]
  have hi (z : ℂ) : (P z).im = u*z.im + a := by simp [P]
  have hc' : MapsTo P closedStrip (collar a b) := by
    intro z hz
    change (P z).im ∈ Icc a b
    rw [hi]
    exact ⟨le_add_of_nonneg_left (mul_nonneg hu.le hz.1),
      by linarith only [hm,mul_le_mul_of_nonneg_left hz.2 hu.le]⟩
  have hd' : MapsTo P openStrip {z | z.im ∈ Ioo a b} := by
    intro z hz
    change (P z).im ∈ Ioo a b
    rw [hi]
    exact ⟨lt_add_of_pos_left _ (mul_pos hu hz.1),
      by linarith only [hm,mul_lt_mul_of_pos_left hz.2 hu]⟩
  have hp : Differentiable ℂ P := by unfold P; fun_prop
  have h : Strip.Regular (F ∘ P) := by
    obtain ⟨C,hC,hb⟩ := he
    refine ⟨hc.comp hp.continuous.continuousOn hc',hd.comp hp.differentiableOn hd',
      ν*u,C,mul_pos hν hu,hC,?_⟩
    intro z hz
    apply (hb _ (hc' hz)).trans_eq
    rw [hr,abs_mul,abs_of_pos hu,← mul_assoc,neg_mul_eq_neg_mul]
  have hh (s : ℝ) :
      Strip.trace (F ∘ P) s = fun x => Strip.trace F (u*s+a) (u*x) := by
    funext x
    simp only [Strip.trace,Function.comp_apply,P,Complex.ofReal_add,Complex.ofReal_mul]
    congr 1
    ring
  have hl := h.integral_trace_eq (right_mem_Icc.mpr pi_pos.le)
  rw [hh,hh,hm,mul_zero,zero_add,sub_add_cancel,Measure.integral_comp_mul_left,
    Measure.integral_comp_mul_left] at hl
  exact smul_right_injective ℂ (by positivity : |u⁻¹| ≠ 0) hl

theorem control_weaken {F : ℂ → ℂ} {p q : ℝ} (h : CornerControl T p F) (hq : q ≤ p) :
    CornerControl T q F := by
  obtain ⟨C,hC,hb⟩ := h.bound
  refine ⟨h.1,?_⟩
  intro w hw
  have hm : ∀ᶠ z in 𝓝[away T] w, ‖diskFactor T z‖ < 1 :=
    ((diskFactor_cont T).norm.continuousWithinAt (x := w)).eventually
      (gt_mem_nhds (by dsimp; rw [diskFactor_eq_zero.mpr hw,norm_zero]; exact zero_lt_one))
  refine ⟨C,?_⟩
  filter_upwards [self_mem_nhdsWithin,hm] with z hz he
  exact (hb z hz).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_ge (diskFactor_pos hz.2) he.le hq) hC.le)

private theorem root_control (T : ℝ) : CornerControl T (1/2) (Contour.root T) := by
  refine ⟨fun _ hz => (Contour.root_diff hz).continuousAt.continuousWithinAt,fun _ _ => ⟨1,?_⟩⟩
  filter_upwards [self_mem_nhdsWithin] with z hz
  rw [Contour.root_norm hz,Real.sqrt_eq_rpow,one_mul]

theorem TailStrip.shift (h : TailStrip T ν a b y S M E)
    (hT : T ∈ Ioo 0 π) (hd : d < 1) (hν : 0 < ν)
    (ha : 0 ≤ a) (hb : b ≤ π) (hab : a < b)
    (hA : DifferentiableOn ℂ A disk) (hc : CornerControl T (1/2-d) A) (n : ℕ) :
    (∫ x, Strip.trace (stripMoment T E A n) a x) =
      ∫ x, Strip.trace (stripMoment T E A n) b x := by
  have hsub : collar a b ⊆ closedStrip :=
    fun _ hz => ⟨ha.trans hz.1,hz.2.trans hb⟩
  have hsub' : {z : ℂ | z.im ∈ Ioo a b} ⊆ openStrip :=
    fun _ hz => ⟨ha.trans_lt hz.1,hz.2.trans_le hb⟩
  have hcl : {z : ℂ | z.im ∈ Ioo a b} ⊆ collar a b := fun _ hz => ⟨hz.1.le,hz.2.le⟩
  have hr := Contour.control_mul (root_control T) hc
  have hdχ : DifferentiableOn ℂ (chi T) (collar a b) :=
    fun _ hz => (chi_analytic hT (hsub hz)).differentiableAt.differentiableWithinAt
  apply shift_integral hab hν
  · exact ((hdχ.continuousOn.pow n).mul h.analytic.continuousOn).mul
      (hr.1.comp hdχ.continuousOn fun _ hz => chi_mem_away hT (hsub hz))
  · have hroot : DifferentiableOn ℂ (Contour.root T) disk :=
      fun _ hz => (Contour.root_diff (ball_subset_away T hz)).differentiableWithinAt
    exact (((hdχ.mono hcl).pow n).mul (h.analytic.differentiableOn.mono hcl)).mul
      ((hroot.mul hA).comp (hdχ.mono hcl) fun _ hz => chi_mem_disk hT (hsub' hz))
  · obtain ⟨C,hC,hb'⟩ := (control_weaken hr (by linarith : 0 ≤ 1/2 + (1/2-d))).bound
    obtain ⟨D,hD,hE⟩ := h.bound
    refine ⟨D*C,by positivity,?_⟩
    intro z hz
    have hz' := chi_mem_away hT (hsub hz)
    have h1 := hb' _ hz'
    rw [Real.rpow_zero,mul_one] at h1
    have h2 := pow_le_one₀ (norm_nonneg _) (mem_closedBall_zero_iff.mp hz'.1) (n := n)
    rw [stripMoment,norm_mul,norm_mul,norm_pow]
    apply (mul_le_mul (mul_le_mul h2 (hE z hz) (norm_nonneg _) zero_le_one) h1
      (norm_nonneg _) (by positivity)).trans_eq
    ring

end TetrationEnergy.Single.Rate


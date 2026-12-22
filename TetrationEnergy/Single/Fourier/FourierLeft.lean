import TetrationEnergy.Single.Fourier.FourierEnd

/-!
Convergence of the two damped shift errors on every left half-line.
The estimate at the negative end is uniform; on compact intervals we
use local uniform convergence of the two physical polynomials.
-/
set_option autoImplicit false
noncomputable section

namespace TetrationEnergy.Single.Strip

open Set Filter Topology Metric Real MeasureTheory
open Complex (I normSq)

variable {T p κ L y u δ : ℝ} {D : ℂ} {U V X : ℂ → ℂ} {P Q : ℕ → ℂ → ℂ} {c : ℕ → ℝ}

private theorem integral_normSq_tendsto {f : ℕ → ℝ → ℂ} (b : ℝ) (hp : 0 < p)
    (hc : ∀ i, Continuous (f i))
    (ht : ∀ x, Tendsto (fun i => f i x) atTop (𝓝 0))
    (hk : ∀ a : ℝ, ∃ B : ℝ, ∀ᶠ i in atTop, ∀ x ∈ Icc a b, ‖f i x‖ ≤ B)
    (he : ∃ M C : ℝ, 0 ≤ C ∧ ∀ᶠ i in atTop, ∀ x ≤ M,
      ‖f i x‖ ≤ C * (Real.exp (p*x) + Real.exp x)) :
    Tendsto (fun i => ∫ x in Iic b, normSq (f i x)) atTop (𝓝 0) := by
  obtain ⟨M, C, hC, he'⟩ := he
  obtain ⟨B, hb⟩ := hk M
  let A := max C (B / Real.exp M)
  have hA : 0 ≤ A := hC.trans (le_max_left _ _)
  have hh : ∀ᶠ i in atTop, ∀ x ∈ Iic b, ‖f i x‖ ≤ A * (Real.exp (p*x) + Real.exp x) := by
    filter_upwards [he', hb] with i hi hi' x hx
    rcases le_total x M with h | h
    · exact (hi x h).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    · have ha : B ≤ A * Real.exp M :=
        (div_le_iff₀ (exp_pos _)).mp (le_max_right _ _)
      exact (hi' x ⟨h, hx⟩).trans (ha.trans (mul_le_mul_of_nonneg_left
        ((exp_le_exp.mpr h).trans (le_add_of_nonneg_left (exp_pos _).le)) hA))
  let bound := fun x => 2 * A^2 * (Real.exp ((2*p)*x) + Real.exp (2*x))
  have hi : IntegrableOn bound (Iic b) :=
    (((integrableOn_exp_mul_Iic (show 0 < 2*p by positivity) b).add
      (integrableOn_exp_mul_Iic (show 0 < (2:ℝ) by norm_num) b))).const_mul _
  have hb' : ∀ᶠ i in atTop, ∀ᵐ x ∂volume.restrict (Iic b), ‖normSq (f i x)‖ ≤ bound x := by
    filter_upwards [hh] with i hi'
    filter_upwards [ae_restrict_mem measurableSet_Iic] with x hx
    rw [Real.norm_of_nonneg (Complex.normSq_nonneg _), Complex.normSq_eq_norm_sq]
    apply (pow_le_pow_left₀ (norm_nonneg _) (hi' x hx) 2).trans
    dsimp only [bound]
    rw [mul_assoc (2:ℝ) p x, two_mul (p*x), two_mul x, Real.exp_add, Real.exp_add]
    nlinarith only [sq_nonneg (A * Real.exp (p*x) - A * Real.exp x)]
  have hh' := tendsto_integral_filter_of_dominated_convergence (F := fun i x => normSq (f i x))
    (f := fun _ => (0:ℝ)) bound
    (Eventually.of_forall fun i => (Complex.continuous_normSq.comp (hc i)).aestronglyMeasurable)
    hb' hi (ae_of_all _ fun x => by simpa [Complex.normSq_eq_norm_sq] using (ht x).norm.pow 2)
  simpa only [integral_zero] using hh'

private theorem scaled_damp_tendsto {s : Set ℂ} {z : ℂ}
    (ht : TendstoLocallyUniformlyOn (fun i w => (c i:ℂ) * P i w) 0 atTop s)
    (hs : U (chi T z) ∈ s) :
    Tendsto (fun i => damp (scaledPull T (c i) (P i) U) z) atTop (𝓝 0) := by
  simpa only [damp, scaledPull, pull, Pi.zero_apply, zero_div, mul_zero, mul_div_assoc] using
    ((ht.tendsto_at hs).div_const (deriv U (chi T z))).const_mul (eta z)

private theorem scaled_damp_bounded {s : Set ℂ} {Z : ℝ → ℂ}
    (hU : Chart T p U) (ht : TendstoLocallyUniformlyOn (fun i w => (c i:ℂ) * P i w) 0 atTop s)
    (hc : Continuous Z) (hz : ∀ x, Z x ∈ closedStrip) (hs : ∀ x, U (chi T (Z x)) ∈ s)
    (a b : ℝ) :
    ∃ B : ℝ, ∀ᶠ i in atTop, ∀ x ∈ Icc a b,
      ‖damp (scaledPull T (c i) (P i) U) (Z x)‖ ≤ B := by
  have hχ : Continuous (fun x => chi T (Z x)) := by
    apply continuous_iff_continuousAt.mpr
    exact fun x => (chi_analytic hU.angle (hz x)).continuousAt.comp (hc.continuousAt)
  have ha (x : ℝ) := chi_mem_away hU.angle (hz x)
  have hu : Continuous (fun x => U (chi T (Z x))) :=
    hU.continuous.comp_continuous hχ (fun x => (ha x).1)
  have hd : Continuous (fun x => (deriv U (chi T (Z x)))⁻¹) :=
    hU.reciprocal.1.comp_continuous hχ ha
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hd.continuousOn (s := Icc a b))
  let K := (fun x => U (chi T (Z x))) '' Icc a b
  have hK : IsCompact K := isCompact_Icc.image hu
  have hKs : K ⊆ s := by rintro _ ⟨x, _, rfl⟩; exact hs x
  have ht' := (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hK).mp (ht.mono hKs)
  refine ⟨B, ?_⟩
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp ht' 1 zero_lt_one] with i hi x hx
  have h : ‖(c i:ℂ) * P i (U (chi T (Z x)))‖ ≤ 1 := by
    have hm := hi (U (chi T (Z x))) (mem_image_of_mem _ hx)
    simpa only [Pi.zero_apply, dist_zero_left] using hm.le
  rw [damp, scaledPull, pull, div_eq_mul_inv, ← mul_assoc (c i : ℂ), norm_mul, norm_mul]
  exact (mul_le_of_le_one_left (by positivity) (norm_eta_le_one (hz x))).trans
    ((mul_le_of_le_one_left (norm_nonneg _) h).trans (hB x hx))

theorem EndMatch.integral (hm : EndMatch T κ y D U V)
    (hU : Chart T p U) (hV : Chart T p V) (hy : y ∈ Icc 0 π)
    (hD : y + D.im ∈ Ioo 0 π) (ha : TubeAgreement κ P Q c)
    (hg : ∀ᶠ i in atTop, DiskGrowth T 1 (fun v => (c i:ℂ) * pull (Q i) V v))
    (hr : ∀ i, Regular (scaledPull T (c i) (P i) U))
    (hq : ∀ i, Regular (scaledPull T (c i) (Q i) V))
    (ht : TendstoLocallyUniformlyOn (fun i w => (c i:ℂ) * P i w) 0 atTop
      (V '' disk ∩ tube κ))
    (ht' : TendstoLocallyUniformlyOn (fun i w => (c i:ℂ) * Q i w) 0 atTop (V '' disk))
    (b : ℝ) :
    Tendsto (fun i => ∫ x in Iic b, normSq (defect D (scaledPull T (c i) (P i) U)
      (scaledPull T (c i) (Q i) V) (delta x y))) atTop (𝓝 0) := by
  have hz (x : ℝ) : delta x y ∈ closedStrip := ofReal_add_mul_I_mem x hy
  have hz' (x : ℝ) : delta x y + D ∈ openStrip := by simpa [openStrip] using hD
  have hw (x : ℝ) := open_subset_closed (hz' x)
  have hv (x : ℝ) : V (chi T (delta x y + D)) ∈ V '' disk :=
    mem_image_of_mem _ (chi_mem_disk hV.angle (hz' x))
  have hc : Continuous (fun x => delta x y) := by unfold delta; fun_prop
  have hc' : Continuous (fun x => delta x y + D) := hc.add continuous_const
  refine integral_normSq_tendsto b hU.positive ?_ ?_ ?_ (hm.bound hU hV hy hD ha hg hq)
  · intro i
    exact ((hr i).damp.cont.comp_continuous hc hz).sub
      (continuous_const.mul ((hq i).damp.cont.comp_continuous hc' hw))
  · intro x
    simpa only [defect, mul_zero, sub_zero] using
      (scaled_damp_tendsto ht (hm.arc x)).sub
        ((scaled_damp_tendsto ht' (hv x)).const_mul (Complex.exp (-D)))
  · intro a
    obtain ⟨A, hA⟩ := scaled_damp_bounded hU ht hc hz hm.arc a b
    obtain ⟨B, hB⟩ := scaled_damp_bounded hV ht' hc' hw hv a b
    refine ⟨A + ‖Complex.exp (-D)‖ * B, ?_⟩
    filter_upwards [hA, hB] with i hi hi' x hx
    apply (norm_sub_le _ _).trans
    rw [norm_mul]
    exact add_le_add (hi x hx) (mul_le_mul_of_nonneg_left (hi' x hx) (norm_nonneg _))

private theorem bottom_defect (u δ : ℝ) (F G : ℂ → ℂ) (x : ℝ) :
    defect (delta u δ) G F (delta x 0) = leftError u δ (damp F) (damp G) x := by
  simp [defect, leftError, delta]

private theorem top_defect (u δ : ℝ) (F G : ℂ → ℂ) (x : ℝ) :
    defect (-delta u δ) F G (delta x π) = rightError u δ (damp F) (damp G) x := by
  simp only [defect, rightError, trace, delta, neg_neg, sub_eq_add_neg]

/-- Under normalization it is enough that the scaled cost is eventually
at most one. No rate of convergence of the polynomials is required. -/
theorem ShiftGeometry.error_Iic {d : ℝ}
    (h : ShiftGeometry L κ T u δ X) (hX : DiskGeometry T d X)
    (hL : 0 < L) (hκ : 1 < κ) (hδ : δ ∈ Ioo 0 π)
    {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) (v : ∀ i, Data (φ i))
    (hv : ∀ i, (v i).Glued L) (hc : ∀ i, 0 < c i)
    (hn : ∀ᶠ i in atTop, c i * traceGauge L T X (φ i) (v i) ≤ 1)
    (hb : ∀ᶠ i in atTop, c i * cost κ (v i) ≤ 1)
    (hA : TendstoLocallyUniformlyOn (fun i w => (c i:ℂ) * (v i).A w) 0 atTop
      (X '' disk ∪ (image L X '' disk ∩ tube κ)))
    (hB : TendstoLocallyUniformlyOn (fun i w => (c i:ℂ) * (v i).B w) 0 atTop
      (image L X '' disk ∪ (X '' disk ∩ tube κ))) (b : ℝ) :
    Tendsto (fun i => ∫ x in Iic b, physicalError u δ
      (damp (scaledPull T (c i) (v i).A X))
      (damp (scaledPull T (c i) (v i).B (image L X))) x) atTop (𝓝 0) := by
  have ha := tubeAgreement_of_data hκ hφ v hc hb
  have hr (i : ℕ) := scaled_regular hX hL (v i) (c i)
  have hg : ∀ᶠ i in atTop,
      DiskGrowth T 1 (fun w => (c i:ℂ) * pull (v i).A X w) ∧
      DiskGrowth T 1 (fun w => (c i:ℂ) * pull (v i).B (image L X) w) := by
    filter_upwards [hn] with i hi
    obtain ⟨h₁, h₂⟩ := (hX.diskTrace hL).fields_growth hL (v i) (hv i)
    have hN : 0 ≤ traceGauge L T X (φ i) (v i) := Real.sqrt_nonneg _
    exact ⟨h₁.scale (hc i).le hN hi, h₂.scale (hc i).le hN hi⟩
  have h₁ := h.bottom.integral (rightChart hX hL) (leftChart hX)
    (left_mem_Icc.mpr pi_pos.le) (by simpa using hδ) ha
    (hg.mono fun _ hi => hi.1) (fun i => (hr i).2) (fun i => (hr i).1)
    (hB.mono subset_union_right) (hA.mono subset_union_left) b
  have h₂ := h.top.integral (leftChart hX) (rightChart hX hL)
    (right_mem_Icc.mpr pi_pos.le)
    (by rw [Complex.neg_im, delta_im]; exact ⟨by linarith [hδ.2], by linarith [hδ.1]⟩)
    ha.symm (hg.mono fun _ hi => hi.2) (fun i => (hr i).1) (fun i => (hr i).2)
    (hA.mono subset_union_right) (hB.mono subset_union_left) b
  simp_rw [bottom_defect] at h₁
  simp_rw [top_defect] at h₂
  have ht := h₁.add h₂
  rw [add_zero] at ht
  refine ht.congr' (Eventually.of_forall fun i => ?_)
  have hd : δ ∈ Icc 0 π := ⟨hδ.1.le, hδ.2.le⟩
  exact (integral_add
    (leftError_inL12 (hr i).1.damp (hr i).2.damp hd u).normSq.physical.integrableOn
    (rightError_inL12 (hr i).1.damp (hr i).2.damp hd u).normSq.physical.integrableOn).symm

/-- The normalized sequence version used in the contradiction argument. -/
theorem ShiftGeometry.error_cutoff {d : ℝ}
    (h : ShiftGeometry L κ T u δ X) (hX : DiskGeometry T d X)
    (hL : 0 < L) (hκ : 1 < κ) (hδ : δ ∈ Ioo 0 π)
    {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) (v : ∀ i, Data (φ i))
    (hv : ∀ i, (v i).Glued L) (c : ℕ → ℝ) (hc : ∀ i, 0 < c i)
    (hn : ∀ i, c i * traceGauge L T X (φ i) (v i) = 1)
    (hb : Tendsto (fun i => c i * cost κ (v i)) atTop (𝓝 0))
    (hA : TendstoLocallyUniformlyOn (fun i w => (c i:ℂ) * (v i).A w) 0 atTop
      (X '' disk ∪ (image L X '' disk ∩ tube κ)))
    (hB : TendstoLocallyUniformlyOn (fun i w => (c i:ℂ) * (v i).B w) 0 atTop
      (image L X '' disk ∪ (X '' disk ∩ tube κ))) :
    Tendsto (fun i => ∫ x in Iic (14:ℝ), physicalError u δ
      (damp (scaledPull T (c i) (v i).A X))
      (damp (scaledPull T (c i) (v i).B (image L X))) x) atTop (𝓝 0) :=
  h.error_Iic hX hL hκ hδ hφ v hv hc (Eventually.of_forall fun i => (hn i).le)
    ((hb.eventually (gt_mem_nhds zero_lt_one)).mono fun _ hi => hi.le) hA hB 14

end TetrationEnergy.Single.Strip

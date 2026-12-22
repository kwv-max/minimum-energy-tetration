import TetrationEnergy.Single.Rate.Estimates.StabilityMatch
import Mathlib.Topology.MetricSpace.Algebra

/-! Local uniform convergence on each trace, followed by dominated convergence
on a whole left half-line. The majorant at the negative end uses the exact
matching estimate and does not bound the normalizing constants. -/

set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Rate
open Set Filter Topology Metric Real MeasureTheory Strip
open Complex (normSq)

variable {T p κ y : ℝ} {D : ℂ} {U V : ℂ → ℂ} {P Q F G : ℕ → ℂ → ℂ}

private theorem trace_limit {s : Set ℂ} {Z : ℝ → ℂ}
    (hU : Chart T p U) (hF : ∀ i, PullOn T U V (P i) (F i))
    (hp : TendstoLocallyUniformlyOn P 0 atTop s) (hs : s ⊆ U '' disk ∪ V '' disk)
    (hc : Continuous Z) (hz : ∀ x, Z x ∈ closedStrip)
    (hu : ∀ x, U (chi T (Z x)) ∈ s) (a : ℂ) :
    TendstoLocallyUniformlyOn (fun i x => a * damp (F i ∘ chi T) (Z x)) 0 atTop univ := by
  let g := fun x => U (chi T (Z x))
  let m := fun x => a * eta (Z x) * (deriv U (chi T (Z x)))⁻¹
  have hχ : Continuous (fun x => chi T (Z x)) := continuous_iff_continuousAt.mpr
    (fun x => (chi_analytic hU.angle (hz x)).continuousAt.comp hc.continuousAt)
  have ha (x : ℝ) := chi_mem_away hU.angle (hz x)
  have hg : Continuous g := hU.continuous.comp_continuous hχ (fun x => (ha x).1)
  have hη : ContinuousOn eta closedStrip :=
    ContinuousOn.inv₀ (by fun_prop) (fun _ hw => denominator_ne_zero hw)
  have hm : Continuous m :=
    (continuous_const.mul (hη.comp_continuous hc hz)).mul
      (hU.reciprocal.1.comp_continuous hχ ha)
  have hm' : TendstoUniformlyOn (fun _ : ℕ => m) m atTop univ :=
    fun _ h => Eventually.of_forall fun _ _ _ => refl_mem_uniformity h
  have ht : TendstoLocallyUniformlyOn (fun i => P i ∘ g) 0 atTop univ :=
    hp.comp g (fun x _ => hu x) hg.continuousOn
  have h := hm'.tendstoLocallyUniformlyOn.mul₀ ht hm.continuousOn continuousOn_const
  rw [mul_zero] at h
  apply h.congr
  intro i x _
  simp only [Pi.mul_apply, Function.comp_apply, m, g, damp, hF i _ (ha x) (hs (hu x)),
    pull, div_eq_mul_inv]
  ring

private theorem left_integral {f : ℕ → ℝ → ℂ} (b : ℝ) (hp : 0 < p)
    (hc : ∀ i, Continuous (f i))
    (ht : TendstoLocallyUniformlyOn f 0 atTop univ)
    (he : ∃ M C : ℝ, 0 ≤ C ∧ ∀ᶠ i in atTop, ∀ x ≤ M,
      ‖f i x‖ ≤ C * (Real.exp (p*x) + Real.exp x)) :
    Tendsto (fun i => ∫ x in Iic b, normSq (f i x)) atTop (𝓝 0) := by
  obtain ⟨M, C, hC, he'⟩ := he
  have hk := (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact
    (isCompact_Icc (a := M) (b := b))).mp (ht.mono (subset_univ _))
  let A := max C (1 / Real.exp M)
  have hA : 0 ≤ A := hC.trans (le_max_left _ _)
  have hh : ∀ᶠ i in atTop, ∀ x ∈ Iic b, ‖f i x‖ ≤ A * (Real.exp (p*x) + Real.exp x) := by
    filter_upwards [he', Metric.tendstoUniformlyOn_iff.mp hk 1 zero_lt_one] with i hi hi' x hx
    rcases le_total x M with h | h
    · exact (hi x h).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    · have hl : ‖f i x‖ ≤ 1 := by
        simpa only [Pi.zero_apply, dist_zero_left] using (hi' x ⟨h, hx⟩).le
      have ha : 1 ≤ A * Real.exp M := (div_le_iff₀ (exp_pos _)).mp (le_max_right _ _)
      exact hl.trans (ha.trans (mul_le_mul_of_nonneg_left
        ((exp_le_exp.mpr h).trans (le_add_of_nonneg_left (exp_pos _).le)) hA))
  let bound := fun x => 2 * A^2 * (Real.exp ((2*p)*x) + Real.exp (2*x))
  have hi : IntegrableOn bound (Iic b) :=
    (((integrableOn_exp_mul_Iic (show 0 < 2*p by positivity) b).add
      (integrableOn_exp_mul_Iic (show 0 < (2:ℝ) by norm_num) b))).const_mul _
  have hb : ∀ᶠ i in atTop, ∀ᵐ x ∂volume.restrict (Iic b), ‖normSq (f i x)‖ ≤ bound x := by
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
    hb hi (ae_of_all _ fun x => by simpa [Complex.normSq_eq_norm_sq] using
      (ht.tendsto_at (mem_univ x)).norm.pow 2)
  simpa only [integral_zero] using hh'

theorem matched_integral (hm : EndMatch T κ y D U V)
    (hU : Chart T p U) (hV : Chart T p V) (hy : y ∈ Icc 0 π)
    (hD : y + D.im ∈ Ioo 0 π)
    (ha : ∀ i, PullOn T U V (P i) (F i)) (hb : ∀ i, PullOn T V U (Q i) (G i))
    (hr : TendstoLocallyUniformlyOn (P - Q) 0 atTop (tube κ))
    (hg : ∀ i, DiskGrowth T 1 (G i))
    (hF : ∀ i, Strip.Regular (F i ∘ chi T)) (hG : ∀ i, Strip.Regular (G i ∘ chi T))
    (ht : TendstoLocallyUniformlyOn P 0 atTop (V '' disk ∩ tube κ))
    (ht' : TendstoLocallyUniformlyOn Q 0 atTop (V '' disk)) (b : ℝ) :
    Tendsto (fun i => ∫ x in Iic b, normSq (defect D (F i ∘ chi T)
      (G i ∘ chi T) (delta x y))) atTop (𝓝 0) := by
  have hz (x : ℝ) : delta x y ∈ closedStrip := ofReal_add_mul_I_mem x hy
  have hz' (x : ℝ) : delta x y + D ∈ openStrip := by simpa [openStrip] using hD
  have hw (x : ℝ) := open_subset_closed (hz' x)
  have hv (x : ℝ) : V (chi T (delta x y + D)) ∈ V '' disk :=
    mem_image_of_mem _ (chi_mem_disk hV.angle (hz' x))
  have hc : Continuous (fun x => delta x y) := by unfold delta; fun_prop
  have hc' : Continuous (fun x => delta x y + D) := hc.add continuous_const
  refine left_integral b hU.positive ?_ ?_ (left_end_bound hm hU hV hy hD ha hb hr hg hG)
  · intro i
    exact ((hF i).damp.cont.comp_continuous hc hz).sub
      (continuous_const.mul ((hG i).damp.cont.comp_continuous hc' hw))
  · have hs := trace_limit hU ha ht (inter_subset_left.trans subset_union_right) hc hz hm.arc 1
    have ht'' := trace_limit hV hb ht' subset_union_left hc' hw hv (Complex.exp (-D))
    simpa only [defect, one_mul, sub_zero] using! hs.sub ht''

end TetrationEnergy.Single.Rate

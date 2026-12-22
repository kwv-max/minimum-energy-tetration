import TetrationEnergy.Single.Rate.Reference.PeriodRadius

/-!
# Removing the singularity at a periodic end

The product of the descended function with its coordinate extends
continuously by zero. The removable singularity theorem makes the
product holomorphic. Its divided difference then recovers the original
function away from zero and is holomorphic at zero as well.
-/

set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Rate
open Set Filter Topology Metric Complex
open scoped Real

variable {a b R r μ : ℝ} {D σ : ℂ} {f g : ℂ → ℂ}

theorem period_removable (hr : 0 < r)
    (ha : AnalyticOnNhd ℂ g (ball (0:ℂ) r \ {0}))
    (ht : Tendsto (fun q => q * g q) (𝓝[≠] (0:ℂ)) (𝓝 0)) :
    ∃ G : ℂ → ℂ, AnalyticAt ℂ G 0 ∧ ∀ q : ℂ, q ≠ 0 → G q = g q := by
  let F : ℂ → ℂ := fun q => q * g q
  have hc : ContinuousAt F 0 := by
    rw [← continuousWithinAt_compl_self]
    simpa only [ContinuousWithinAt,F,zero_mul] using ht
  have hb := ball_mem_nhds (0:ℂ) hr
  have hd : DifferentiableOn ℂ F (ball (0:ℂ) r) :=
    (Complex.differentiableOn_compl_singleton_and_continuousAt_iff hb).mp
      ⟨differentiableOn_id.mul ha.differentiableOn,hc⟩
  refine ⟨dslope F 0,((Complex.differentiableOn_dslope hb).mpr hd).analyticAt hb,?_⟩
  intro q hq
  rw [dslope_of_ne _ hq,slope_def_field]
  simp only [F,zero_mul,sub_zero,mul_div_cancel_left₀ _ hq]

/-- The descent is valid on the original half strip and is analytic on its
whole exponential image, with the missing center filled in. The rate `μ`
can be any real number strictly below the real part of the exponent. -/
theorem periodic_end_on_image (hd : 0 < D.im) (hw : D.im < b-a)
    (hs : σ * D = 2 * (π:ℂ) * I) (hσ : 0 < σ.re) (he : μ < σ.re)
    (ha : AnalyticOnNhd ℂ f (halfBand a b R))
    (hp : ∀ z ∈ halfBand a b R, z+D ∈ halfBand a b R → f (z+D) = f z)
    (hg : ∃ C : ℝ, 0 < C ∧ ∀ z ∈ halfBand a b R, ‖f z‖ ≤ C * Real.exp (-μ*z.re)) :
    ∃ g : ℂ → ℂ, AnalyticOnNhd ℂ g (insert 0 ((fun z => exp (σ*z)) '' halfBand a b R)) ∧
      ∀ z ∈ halfBand a b R, f z = g (exp (σ*z)) := by
  obtain ⟨g,hg₁,hg₂⟩ := periodic_descent (halfBand_open a b R) (halfBand_convex a b R)
    hs ha hp
  have ht := period_product_zero hd hw hs hσ he hg₂ hg
  obtain ⟨G,hG,hq⟩ := period_removable (periodRadius_pos a b R σ)
    (hg₁.mono (period_punctured hd hw hs hσ R)) ht
  refine ⟨G,?_,fun z hz => (hg₂ z hz).trans (hq _ (exp_ne_zero _)).symm⟩
  intro q h
  rcases h with h|h
  · exact h.symm ▸ hG
  · have hn : q ≠ 0 := by
      obtain ⟨z,_,rfl⟩ := h
      exact exp_ne_zero _
    apply (hg₁ q h).congr
    filter_upwards [continuousAt_id.eventually_ne hn] with w hw' using (hq _ hw').symm

/-- In the welding application the original growth is bounded by the
reciprocal of `exp z`, so the threshold for descent is `1 < σ.re`. -/
theorem periodic_end (hd : 0 < D.im) (hw : D.im < b-a)
    (hs : σ * D = 2 * (π:ℂ) * I) (he : 1 < σ.re)
    (ha : AnalyticOnNhd ℂ f (halfBand a b R))
    (hp : ∀ z ∈ halfBand a b R, z+D ∈ halfBand a b R → f (z+D) = f z)
    (hg : ∃ C : ℝ, 0 < C ∧ ∀ z ∈ halfBand a b R, ‖f z‖ ≤ C * Real.exp (-z.re)) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g 0 ∧ ∃ r : ℝ, ∀ z ∈ halfBand a b r,
      f z = g (exp (σ*z)) := by
  obtain ⟨g,hg₁,hg₂⟩ := periodic_end_on_image hd hw hs (zero_lt_one.trans he) he ha hp
    (by simpa only [neg_one_mul] using hg)
  exact ⟨g,hg₁ 0 (mem_insert _ _),R,hg₂⟩

/-- Even if the representatives are chosen differently, the resulting
continuous functions determine the same germ at the filled center. -/
theorem period_germ_unique (hd : 0 < D.im) (hw : D.im < b-a)
    (hs : σ * D = 2 * (π:ℂ) * I) (hσ : 0 < σ.re)
    (hf : ContinuousAt f 0) (hg : ContinuousAt g 0)
    (he : ∀ z ∈ halfBand a b R, f (exp (σ*z)) = g (exp (σ*z))) :
    f =ᶠ[𝓝 (0:ℂ)] g := by
  have hr := ball_mem_nhds (0:ℂ) (periodRadius_pos a b R σ)
  have hp : f =ᶠ[𝓝[≠] (0:ℂ)] g := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds hr,self_mem_nhdsWithin] with q hq hn
    obtain ⟨z,hz,rfl⟩ := period_punctured hd hw hs hσ R (show q ∈
      ball (0:ℂ) (periodRadius a b R σ) \ {0} from ⟨hq,hn⟩)
    exact he z hz
  have h₀ := tendsto_nhds_unique (hf.continuousWithinAt.tendsto.congr' hp)
    hg.continuousWithinAt.tendsto
  filter_upwards [eventually_nhdsWithin_iff.mp hp] with q hq
  rcases eq_or_ne q 0 with rfl|hn
  · exact h₀
  · exact hq hn

/-- Subtracting the constant term gains one full factor of the exponential
coordinate. This estimate is uniform in the imaginary coordinate. -/
theorem period_remainder (hσ : 0 < σ.re) (ha : AnalyticAt ℂ g 0)
    (hf : ∀ z ∈ halfBand a b R, f z = g (exp (σ*z))) :
    ∃ C r : ℝ, 0 < C ∧ r ≤ R ∧ ∀ z ∈ halfBand a b r,
      ‖f z - g 0‖ ≤ C * Real.exp (σ.re*z.re) := by
  let K := ‖dslope g 0 0‖ + 1
  have hk : 0 < K := by unfold K; positivity
  have hh : ∀ᶠ q in 𝓝 (0:ℂ), ‖dslope g 0 q‖ < K :=
    (continuousAt_dslope_same.mpr ha.differentiableAt).norm.eventually
      (gt_mem_nhds (by unfold K; linarith))
  obtain ⟨r,hr⟩ := period_eventually a b hσ (hh.filter_mono nhdsWithin_le_nhds)
  let M := |σ.im| * (|a| + |b|)
  refine ⟨K * Real.exp M,min R r,by positivity,min_le_left _ _,?_⟩
  intro z hz
  have hz₁ : z ∈ halfBand a b R := halfBand_mono (min_le_left _ _) hz
  have hz₂ : z ∈ halfBand a b r := halfBand_mono (min_le_right _ _) hz
  rw [hf z hz₁,← sub_smul_dslope,sub_zero,norm_smul,norm_exp,mul_re]
  calc
    _ ≤ Real.exp (M + σ.re*z.re) * K := by
      refine mul_le_mul (Real.exp_le_exp.mpr ?_) (hr z hz₂).le (norm_nonneg _)
        (Real.exp_pos _).le
      unfold M
      linarith only [(abs_le.mp (period_im_bound σ hz.1)).1]
    _ = _ := by rw [Real.exp_add]; ring

end TetrationEnergy.Single.Rate

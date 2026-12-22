import TetrationEnergy.Single.Rate.Reference.PeriodFiber
import Mathlib.Analysis.Complex.RemovableSingularity

/-!
# The punctured disk at a periodic end

The imaginary coordinate stays in a bounded interval. Consequently the
exponential image of the half strip contains an explicit punctured disk,
and moving the real cutoff to the left puts the entire image close to zero.
-/

set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Rate
open Set Filter Topology Metric Complex
open scoped Real

variable {a b R r μ : ℝ} {D σ z : ℂ} {f g : ℂ → ℂ}

/-- Radius guaranteed for the image of the left half strip. -/
def periodRadius (a b R : ℝ) (σ : ℂ) : ℝ :=
  Real.exp (σ.re * R - |σ.im| * (|a| + |b|))

theorem periodRadius_pos (a b R : ℝ) (σ : ℂ) : 0 < periodRadius a b R σ :=
  Real.exp_pos _

theorem period_im_bound (σ : ℂ) (hz : z.im ∈ Ioo a b) :
    |σ.im * z.im| ≤ |σ.im| * (|a| + |b|) := by
  rw [abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  exact abs_le.mpr ⟨by linarith [hz.1,neg_le_abs a,abs_nonneg b],
    by linarith [hz.2,le_abs_self b,abs_nonneg a]⟩

theorem period_left (hσ : 0 < σ.re) (hz : z.im ∈ Ioo a b)
    (h : ‖exp (σ*z)‖ < periodRadius a b R σ) : z.re < R := by
  rw [norm_exp,mul_re,periodRadius,Real.exp_lt_exp] at h
  exact (mul_lt_mul_iff_right₀ hσ).mp (by linarith [(abs_le.mp (period_im_bound σ hz)).2])

/-- Every sufficiently small nonzero value has a representative in the half strip. -/
theorem period_punctured (hd : 0 < D.im) (hw : D.im < b-a)
    (hs : σ * D = 2 * (π:ℂ) * I) (hσ : 0 < σ.re) (R : ℝ) :
    ball (0:ℂ) (periodRadius a b R σ) \ {0} ⊆
      (fun z => exp (σ*z)) '' halfBand a b R := by
  intro q hq
  let w := log q / σ
  obtain ⟨n,hn⟩ := period_shift hd hw w
  have he : exp (σ*(w + n • D)) = q := by
    rw [(period_fiber hs).mpr (show ∃ m : ℤ, w + n • D = w + m • D from ⟨n,rfl⟩)]
    rw [show σ*w = log q from mul_div_cancel₀ _ (period_factor_ne hs),exp_log hq.2]
  exact ⟨_,⟨hn,period_left hσ hn (by rw [he]; exact mem_ball_zero_iff.mp hq.1)⟩,he⟩

/-- A punctured germ at zero pulls back to the whole strip sufficiently far to the left. -/
theorem period_eventually (a b : ℝ) (hσ : 0 < σ.re) {P : ℂ → Prop}
    (h : ∀ᶠ q in 𝓝[≠] (0:ℂ), P q) :
    ∃ r : ℝ, ∀ z ∈ halfBand a b r, P (exp (σ*z)) := by
  obtain ⟨ε,hε,hu⟩ := Metric.eventually_nhds_iff_ball.mp (eventually_nhdsWithin_iff.mp h)
  refine ⟨(Real.log ε - |σ.im| * (|a| + |b|)) / σ.re,?_⟩
  intro z hz
  apply hu _ _ (exp_ne_zero _)
  rw [mem_ball_zero_iff,norm_exp,mul_re,← Real.lt_log_iff_exp_lt hε]
  have hl := (lt_div_iff₀ hσ).mp hz.2
  linarith only [hl,(abs_le.mp (period_im_bound σ hz.1)).1]

/-- Growth strictly slower than the reciprocal exponential coordinate
makes the product of the coordinate and the descended function tend to zero. -/
theorem period_product_zero (hd : 0 < D.im) (hw : D.im < b-a)
    (hs : σ * D = 2 * (π:ℂ) * I) (hσ : 0 < σ.re) (he : μ < σ.re)
    (hf : ∀ z ∈ halfBand a b R, f z = g (exp (σ*z)))
    (hg : ∃ C : ℝ, 0 < C ∧ ∀ z ∈ halfBand a b R, ‖f z‖ ≤ C * Real.exp (-μ*z.re)) :
    Tendsto (fun q => q * g q) (𝓝[≠] (0:ℂ)) (𝓝 0) := by
  obtain ⟨C,hC,hb⟩ := hg
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let r := min R ((Real.log (ε/C) - |σ.im| * (|a| + |b|)) / (σ.re - μ))
  have hr := periodRadius_pos a b r σ
  filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (0:ℂ) hr),
    self_mem_nhdsWithin] with q hq hn
  obtain ⟨z,hz,rfl⟩ := period_punctured hd hw hs hσ r (show q ∈
    ball (0:ℂ) (periodRadius a b r σ) \ {0} from ⟨hq,hn⟩)
  have hz' : z ∈ halfBand a b R := halfBand_mono (min_le_left _ _) hz
  have hu := (lt_div_iff₀ (sub_pos.mpr he)).mp
    (hz.2.trans_le (min_le_right _ _))
  rw [dist_zero_right,norm_mul,← hf z hz',norm_exp,mul_re]
  calc
    _ ≤ Real.exp (σ.re*z.re - σ.im*z.im) * (C * Real.exp (-μ*z.re)) :=
      mul_le_mul_of_nonneg_left (hb z hz') (Real.exp_pos _).le
    _ = C * Real.exp (σ.re*z.re - σ.im*z.im + -μ*z.re) := by
      rw [Real.exp_add,mul_left_comm]
    _ < C * Real.exp (Real.log (ε/C)) := by
      apply mul_lt_mul_of_pos_left _ hC
      rw [Real.exp_lt_exp]
      linarith only [hu,(abs_le.mp (period_im_bound σ hz.1)).1]
    _ = ε := by rw [Real.exp_log (div_pos hε hC),mul_div_cancel₀ _ hC.ne']

end TetrationEnergy.Single.Rate

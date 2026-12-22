import TetrationEnergy.Single.Rate.Fourier.MomentArcs

/-! Uniform decay of the tested positive moments. The width ε is fixed by
the collar, independently of n, the test and its growth constant. -/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Rate
open Set Filter Topology Real MeasureTheory Metric Strip
open Complex (I)
open scoped ComplexConjugate
variable {T d ν a b y c K : ℝ} {S M E A : ℂ → ℂ}

/-- The estimate on the two interior lines transfers to the actual boundary
moment by Cauchy transport and cancellation of the holomorphic part. -/
theorem smallMoments (hT : T ∈ Ioo (0:ℝ) π) (hd : 1/2 ≤ d) (hd' : d < 1)
    (hν : 2 < ν) (hc : CornerControl T (1-d) S) (ht : CollarData T ν S) :
    SmallMoments T d ν S := by
  obtain ⟨M,E₀,E₁,ε,hε,hM,hm,h₀,h₁⟩ := ht
  have hν' : 0 < ν := by linarith
  have hs := sin_pos_of_pos_of_lt_pi hT.1 hT.2
  have he : ε ∈ Ioo 0 π := ⟨hε.1,by linarith [hε.2,pi_pos]⟩
  have hp : π-ε ∈ Ioo 0 π := ⟨sub_pos.mpr he.2,sub_lt_self _ he.1⟩
  obtain ⟨C₀,hC₀,hb₀⟩ := h₀.shift_bound hT hν' he (right_mem_Icc.mpr he.1.le)
  obtain ⟨C₁,hC₁,hb₁⟩ := h₁.shift_bound hT hν' hp (left_mem_Icc.mpr hp.2.le)
  refine ⟨(C₁+C₀)/(2*sin T),by positivity,?_⟩
  intro n A K hA ha hg
  have heq := moment_eq_traces hT hd hd' hc hM hm h₀ h₁ hA ha n
  rw [h₀.shift hT hd' hν' le_rfl he.2.le he.1 hA ha,
    ← h₁.shift hT hd' hν' hp.1.le le_rfl hp.2 hA ha] at heq
  have hu : 0 < 2 * sin T := by positivity
  apply le_of_mul_le_mul_left _ hu
  calc
    _ = ‖(↑(2*sin T) : ℂ) * (∫ t in (-T)..(2*π-T), moment T S A n t)‖ := by
      rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hu.le]
    _ ≤ C₁ * K * decay ν n + C₀ * K * decay ν n := by
      rw [heq]
      exact (norm_sub_le _ _).trans (add_le_add (hb₁ n A K hg) (hb₀ n A K hg))
    _ = _ := by field_simp

end TetrationEnergy.Single.Rate


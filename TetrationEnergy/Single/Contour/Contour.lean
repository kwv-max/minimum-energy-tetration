import TetrationEnergy.Single.Contour.ContourPieces

/-!
# High Fourier coefficients of the remainder on the right arc

In the reflected coordinate z = 1/w, positive angular parametrization
corresponds to the negative of the original angle. Thus mode n+1+j has
integrand z^(j+2) homRem(U(z),z)/V(z). The result below includes the
Fourier normalization 1/(2π) and all orders n+1 ≥ 1.
-/
noncomputable section
namespace TetrationEnergy.Single.Contour
open MeasureTheory Real Set Filter Topology Metric
variable {U V : ℂ → ℂ} {κ T : ℝ} {n : ℕ}

/-- Analyticity inside, continuous numerator and denominator up to the
circle, and the existence of a geometric path with scalar pointwise margins.
No Fourier coefficient or estimate on the remainder is assumed. -/
structure Geometry (κ T : ℝ) (U V : ℂ → ℂ) : Prop where
  pos : 0 < κ
  cont : ContinuousOn U (closedBall 0 1)
  den : Denominator V
  diffU : DifferentiableOn ℂ U (ball 0 1)
  diffV : DifferentiableOn ℂ V (ball 0 1)
  arc : Regular V (circleMap 0 1) (-T) T
  path : Chain κ U V (circleMap 0 1 (-T)) (circleMap 0 1 T)

def arcTrace (U V : ℂ → ℂ) (d : Data n) (j : ℕ) (t : ℝ) : ℂ :=
  let z := circleMap 0 1 t
  z^(j+2) * d.homRem (U z) z / V z

def arcCoeff (T : ℝ) (U V : ℂ → ℂ) (d : Data n) (j : ℕ) : ℂ :=
  (2 * (π : ℂ))⁻¹ * ∫ t in (-T)..T, arcTrace U V d j t

theorem sample_arc (U V : ℂ → ℂ) (d : Data n) (j : ℕ) (t : ℝ) :
    sample (numerator U d j) V (circleMap 0 1) 1 t = Complex.I * arcTrace U V d j t := by
  rw [sample_one, numerator,deriv_circleMap]
  unfold arcTrace
  dsimp only
  rw [pow_succ _ (j+1)]
  ring

theorem arcTrace_integrable (h : Geometry κ T U V) (d : Data n) (j : ℕ) :
    IntervalIntegrable (arcTrace U V d j) volume (-T) T := by
  have hi := h.arc.sample_integrable h.den (numerator_cont h.cont d j)
    (show (1:ℝ) ∈ Icc (1/2:ℝ) 1 by norm_num)
  simpa only [sample_arc, ← mul_assoc,neg_mul, Complex.I_mul_I,neg_neg,one_mul] using
    hi.const_mul (-Complex.I)

theorem norm_arcCoeff (h : Geometry κ T U V) (d : Data n) (j : ℕ) :
    ‖arcCoeff T U V d j‖ = ‖(2 * (π : ℂ))⁻¹‖ *
      ‖∫ t in Ioo (-T) T, sample (numerator U d j) V (circleMap 0 1) 1 t‖ := by
  rw [arcCoeff,norm_mul,intervalIntegral.integral_of_le h.arc.le,integral_Ioc_eq_integral_Ioo]
  simp_rw [sample_arc]
  rw [integral_const_mul,norm_mul,Complex.norm_I,one_mul]

/-- Deform the right arc and obtain a common square-summable majorant. -/
theorem arcCoeff_majorant (h : Geometry κ T U V) :
    ∃ w : ℕ → ℝ, Summable (fun j => (w j)^2) ∧
      ∀ {n : ℕ} (d : Data n) (j : ℕ),
        ‖arcCoeff T U V d j‖ ≤ (κ^n * ‖d.tail‖) * w j := by
  obtain ⟨w,hw,hb⟩ := h.path.estimate h.pos h.cont h.den
  let b := ‖(2 * (π : ℂ))⁻¹‖
  refine ⟨fun j => b * w j,?_,?_⟩
  · simp only [mul_pow]
    exact hw.mul_left _
  intro n d j
  obtain ⟨P,hP⟩ := ((numerator_diff h.diffU d j).div h.diffV h.den.ne).isExactOn_ball
  obtain ⟨L,hL,hl⟩ := hb d j P hP
  have he := tendsto_nhds_unique (h.arc.primitive_limit h.den (numerator_cont h.cont d j) hP) hL
  rw [norm_arcCoeff h,he,mul_left_comm _ b]
  exact mul_le_mul_of_nonneg_left hl (norm_nonneg _)

theorem arcCoeff_tsum_bound (h : Geometry κ T U V) :
    ∃ C : ℝ, 0 < C ∧ ∀ {n : ℕ} (d : Data n),
      Summable (fun j => ‖arcCoeff T U V d j‖^2) ∧
      (∑' j : ℕ, ‖arcCoeff T U V d j‖^2) ≤ (C * κ^(n+1) * ‖d.tail‖)^2 := by
  obtain ⟨w,hw,hb⟩ := arcCoeff_majorant h
  let S := ∑' j : ℕ, (w j)^2
  have hS : 0 ≤ S := tsum_nonneg (fun _ => sq_nonneg _)
  have hκ := h.pos
  refine ⟨(Real.sqrt S + 1)/κ,by positivity,?_⟩
  intro n d
  have he (j : ℕ) : ‖arcCoeff T U V d j‖^2 ≤ (κ^n * ‖d.tail‖)^2 * (w j)^2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hb d j) _
  have hs := hw.mul_left ((κ^n * ‖d.tail‖)^2)
  have hi := hs.of_nonneg_of_le (fun _ => sq_nonneg _) he
  refine ⟨hi, (hi.tsum_le_tsum he hs).trans ?_⟩
  rw [tsum_mul_left]
  calc
    _ ≤ (κ^n * ‖d.tail‖)^2 * (Real.sqrt S + 1)^2 := by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      change S ≤ _
      nlinarith [Real.sq_sqrt hS,Real.sqrt_nonneg S]
    _ = _ := by
      rw [← mul_pow, pow_succ κ]
      congr 1
      field_simp

theorem arcCoeff_bound (h : Geometry κ T U V) :
    ∃ C : ℝ, 0 < C ∧ ∀ {n : ℕ} (d : Data n) (s : Finset ℕ),
      ∑ j ∈ s, ‖arcCoeff T U V d j‖^2 ≤ (C * κ^(n+1) * ‖d.tail‖)^2 := by
  obtain ⟨C,hC,hs⟩ := arcCoeff_tsum_bound h
  refine ⟨C,hC,?_⟩
  intro n d s
  exact ((hs d).1.sum_le_tsum s (fun _ _ => sq_nonneg _)).trans (hs d).2

end TetrationEnergy.Single.Contour

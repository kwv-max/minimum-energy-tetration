import TetrationEnergy.Single.Contour.Contour

/-!
# Pairing the contour with a disk function

The factor 1/√(1−|z|²) in a Hardy pointwise bound costs exactly half a
power at the corners. The same positive margin a−1/2 which gave square
summability now gives absolute integrability. At infinity the factor is
bounded by 2, so the cancellation of the order is unchanged.
-/
noncomputable section
namespace TetrationEnergy.Single.Contour
open MeasureTheory Real Set Filter Topology Metric
variable {A U V : ℂ → ℂ} {γ : ℝ → ℂ} {a c q D κ K T : ℝ} {n : ℕ}

/-- A pointwise disk estimate, with no condition on values on the circle. -/
def Growth (A : ℂ → ℂ) (K : ℝ) : Prop :=
  ∀ z ∈ ball (0:ℂ) 1, ‖A z‖ ≤ K / Real.sqrt (1 - ‖z‖^2)

theorem Growth.nonneg (h : Growth A K) : 0 ≤ K := by
  have hz := h 0 (by simp)
  simpa using (norm_nonneg _).trans hz

theorem Growth.bound (h : Growth A K) {z : ℂ} {s : ℝ}
    (hs : 0 < s) (hz : ‖z‖ ≤ 1-s) :
    ‖A z‖ ≤ K / Real.sqrt s := by
  have hi : ‖z‖ < 1 := by linarith
  have hb : s ≤ 1 - ‖z‖^2 := by nlinarith [norm_nonneg z]
  exact (h z (mem_ball_zero_iff.mpr hi)).trans
    (div_le_div_of_nonneg_left h.nonneg (Real.sqrt_pos.2 hs) (Real.sqrt_le_sqrt hb))

theorem Growth.half (h : Growth A K) {z : ℂ} (hz : ‖z‖ ≤ 1/2) : ‖A z‖ ≤ 2*K := by
  apply (h.bound (show (0:ℝ) < 1/4 by norm_num) (by linarith : ‖z‖ ≤ 1-1/4)).trans
  rw [show (1/4:ℝ) = (1/2:ℝ)^2 by norm_num, Real.sqrt_sq (by norm_num)]
  exact le_of_eq (by ring)

def tested (U : ℂ → ℂ) (d : Data n) (A : ℂ → ℂ) (z : ℂ) : ℂ :=
  numerator U d 0 z * A z

theorem tested_norm (U V A : ℂ → ℂ) (γ : ℝ → ℂ) (d : Data n) (r : ℝ) :
    ‖sample (tested U d A) V γ 1 r‖ =
      ‖γ r‖ * ‖d.homRem (U (γ r)) (γ r)‖ * ‖deriv γ r / V (γ r)‖ * ‖A (γ r)‖ := by
  have he : sample (tested U d A) V γ 1 r =
      sample (numerator U d 0) V γ 1 r * A (γ r) := by
    rw [sample_one,sample_one,tested]
    ring
  rw [he,norm_mul,sample_norm,pow_one]

theorem Corner.test_estimate (h : Corner κ U V γ a c q D) (hκ : 0 < κ)
    (d : Data n) (hA : Growth A K) :
    ‖∫ r in Ioo (0:ℝ) 1, sample (tested U d A) V γ 1 r‖ ≤
      (K * κ^n * ‖d.tail‖) * cornerWeight (a-1/2) c q (D / Real.sqrt c) 0 := by
  have hK := hA.nonneg
  have hc := h.slope
  have hD := h.const
  have hq := h.lo
  refine corner_integral (n := n) (by linarith [h.exponent]) hc h.lo h.hi
    (by positivity) (by positivity) ?_
  intro r hr
  have hr' := hr.1
  have hz : ‖γ r‖ ≤ exp (-(c*r)) :=
    (h.radius r hr).trans (by linarith [Real.add_one_le_exp (-(c*r))])
  rw [tested_norm]
  calc
    _ ≤ exp (-(c*r)) * (((n:ℝ)+1) * (κ*q)^n * ‖d.tail‖) *
          (D * r^(a-1)) * (K / Real.sqrt (c*r)) := by
      exact mul_le_mul
        (mul_le_mul (mul_le_mul hz (homRem_bound d _ _ (h.gap r hr)) (norm_nonneg _)
           (exp_pos _).le) (h.speed r hr) (norm_nonneg _) (by positivity))
        (hA.bound (mul_pos hc hr') (h.radius r hr)) (norm_nonneg _) (by positivity)
    _ = _ := by
      rw [mul_pow, Real.sqrt_mul hc.le, show a-1/2-1 = a-1-1/2 by ring,
        Real.rpow_sub hr' (a-1) (1/2), ← Real.sqrt_eq_rpow, pow_one]
      ring

theorem Infinity.test_estimate (h : Infinity κ U V γ c D) (hκ : 0 < κ)
    (d : Data n) (hA : Growth A K) :
    ‖∫ r in Ioo (0:ℝ) 1, sample (tested U d A) V γ 1 r‖ ≤
      (K * κ^n * ‖d.tail‖) * infinityWeight c (2*D) 0 := by
  have hK := hA.nonneg
  have hD := h.const
  refine infinity_integral (n := n) h.slope (by positivity) (by positivity) ?_
  intro r hr
  rw [tested_norm]
  calc
    _ = ‖d.homRem (U (γ r)) (γ r)‖ *
          (‖γ r‖ * ‖deriv γ r / V (γ r)‖) * ‖A (γ r)‖ := by ring
    _ ≤ (((n:ℝ)+1) * (κ*exp (-(c*r)))^n * ‖d.tail‖) * D * (2*K) := by
      exact mul_le_mul
        (mul_le_mul (homRem_bound d _ _ (h.exp_gap hκ hr)) (h.speed r hr) (by positivity)
          (by positivity)) (hA.half (h.radius r hr)) (norm_nonneg _) (by positivity)
    _ = _ := by rw [mul_pow]; ring

theorem Chain.test_estimate {x y : ℂ} (h : Chain κ U V x y) (hκ : 0 < κ)
    (hU : ContinuousOn U (closedBall 0 1)) (hV : Denominator V) :
    ∃ C : ℝ, ∀ {n : ℕ} (d : Data n) {A : ℂ → ℂ} {K : ℝ},
      ContinuousOn A (closedBall 0 1) → Growth A K →
      ∀ P : ℂ → ℂ, (∀ z ∈ ball (0:ℂ) 1, HasDerivAt P (tested U d A z / V z) z) →
        ∃ L : ℂ, Tendsto (fun ρ : ℝ => P (ρ*y) - P (ρ*x)) (𝓝[<] (1:ℝ)) (𝓝 L) ∧
          ‖L‖ ≤ (K * κ^n * ‖d.tail‖) * C := by
  induction h with
  | @corner γ a c q D h =>
    refine ⟨cornerWeight (a-1/2) c q (D / Real.sqrt c) 0,?_⟩
    intro n d A K ha hA P hP
    have ht : ContinuousOn (tested U d A) (closedBall 0 1) := (numerator_cont hU d 0).mul ha
    exact ⟨_,h.path.primitive_limit hV ht hP,h.test_estimate hκ d hA⟩
  | @infinity γ c D h =>
    refine ⟨infinityWeight c (2*D) 0,?_⟩
    intro n d A K ha hA P hP
    have ht : ContinuousOn (tested U d A) (closedBall 0 1) := (numerator_cont hU d 0).mul ha
    exact ⟨_,h.path.primitive_limit hV ht hP,h.test_estimate hκ d hA⟩
  | reverse _ ih =>
    obtain ⟨C,hs⟩ := ih
    refine ⟨C,?_⟩
    intro n d A K ha hA P hP
    obtain ⟨L,hL,hb⟩ := hs d ha hA P hP
    exact ⟨-L,by simpa only [neg_sub] using hL.neg,by rwa [norm_neg]⟩
  | join _ _ left right =>
    obtain ⟨u,hs⟩ := left
    obtain ⟨v,ht⟩ := right
    refine ⟨u+v,?_⟩
    intro n d A K ha hA P hP
    obtain ⟨L,hL,hb⟩ := hs d ha hA P hP
    obtain ⟨M,hM,hc⟩ := ht d ha hA P hP
    refine ⟨L+M, (hL.add hM).congr' (Eventually.of_forall fun ρ => ?_), ?_⟩
    · dsimp
      abel
    · rw [mul_add]
      exact (norm_add_le _ _).trans (add_le_add hb hc)

/-- Unnormalized right-arc pairing. -/
def arcPair (T : ℝ) (U V : ℂ → ℂ) (d : Data n) (A : ℂ → ℂ) : ℂ :=
  ∫ t in (-T)..T, arcTrace U V d 0 t * A (circleMap 0 1 t)

theorem norm_arcPair (h : Geometry κ T U V) (d : Data n) (A : ℂ → ℂ) :
    ‖arcPair T U V d A‖ =
      ‖∫ t in Ioo (-T) T, sample (tested U d A) V (circleMap 0 1) 1 t‖ := by
  have he (t : ℝ) : sample (tested U d A) V (circleMap 0 1) 1 t =
      Complex.I * (arcTrace U V d 0 t * A (circleMap 0 1 t)) := by
    rw [← mul_assoc, ← sample_arc,sample_one,sample_one,tested]
    ring
  rw [arcPair,intervalIntegral.integral_of_le h.arc.le,integral_Ioc_eq_integral_Ioo]
  simp_rw [he]
  rw [integral_const_mul,norm_mul,Complex.norm_I,one_mul]

/-- A common constant for all test functions continuous on the closed disk. -/
theorem arcPair_bound_cont (h : Geometry κ T U V) :
    ∃ C : ℝ, 0 < C ∧ ∀ {n : ℕ} (d : Data n) {A : ℂ → ℂ} {K : ℝ},
      ContinuousOn A (closedBall 0 1) → DifferentiableOn ℂ A (ball 0 1) → Growth A K →
      ‖arcPair T U V d A‖ ≤ C * K * κ^(n+1) * ‖d.tail‖ := by
  obtain ⟨B,hb⟩ := h.path.test_estimate h.pos h.cont h.den
  have hκ := h.pos
  refine ⟨(|B|+1)/κ,by positivity,?_⟩
  intro n d A K ha hd hA
  have ht : ContinuousOn (tested U d A) (closedBall 0 1) := (numerator_cont h.cont d 0).mul ha
  have hf : DifferentiableOn ℂ (tested U d A) (ball 0 1) := (numerator_diff h.diffU d 0).mul hd
  obtain ⟨P,hP⟩ := (hf.div h.diffV h.den.ne).isExactOn_ball
  obtain ⟨L,hL,hl⟩ := hb d ha hA P hP
  have he := tendsto_nhds_unique (h.arc.primitive_limit h.den ht hP) hL
  rw [norm_arcPair h,he]
  have hK := hA.nonneg
  apply hl.trans
  calc
    _ ≤ (K * κ^n * ‖d.tail‖) * (|B|+1) :=
      mul_le_mul_of_nonneg_left ((le_abs_self B).trans (by linarith)) (by positivity)
    _ = _ := by rw [pow_succ]; field_simp

end TetrationEnergy.Single.Contour

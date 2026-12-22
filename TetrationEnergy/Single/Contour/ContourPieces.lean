import TetrationEnergy.Single.Contour.ContourDecay
import TetrationEnergy.Single.Contour.ContourPath
import TetrationEnergy.Single.Estimates.ComplexRemainder

/-!
# Geometric pieces for the deformed Fourier contour

In the disk z = 1/w let U(z) = z Z(1/z), V(z) = z Z'(1/z) √Dₑ(1/z).
After the change of variable the differential for mode n+1+j has numerator
z^(j+1) homRem(U(z), z). The sign is absorbed by reversing the path.

A finite chain can traverse either kind of piece in either orientation.
Compact subarcs with strict margins are corner pieces with exponent a = 1.
-/
noncomputable section
namespace TetrationEnergy.Single.Contour
open MeasureTheory Real Set Filter Topology Metric
variable {N U V P : ℂ → ℂ} {γ : ℝ → ℂ} {a c q D κ : ℝ} {n : ℕ}

def numerator (U : ℂ → ℂ) (d : Data n) (j : ℕ) (z : ℂ) : ℂ :=
  z^(j+1) * d.homRem (U z) z

theorem numerator_cont (hU : ContinuousOn U (closedBall 0 1)) (d : Data n) (j : ℕ) :
    ContinuousOn (numerator U d j) (closedBall 0 1) := by
  unfold numerator Data.homRem
  fun_prop

theorem numerator_diff (hU : DifferentiableOn ℂ U (ball 0 1)) (d : Data n) (j : ℕ) :
    DifferentiableOn ℂ (numerator U d j) (ball 0 1) := by
  unfold numerator Data.homRem
  fun_prop

theorem sample_norm (U V : ℂ → ℂ) (γ : ℝ → ℂ) (d : Data n) (j : ℕ) (r : ℝ) :
    ‖sample (numerator U d j) V γ 1 r‖ =
      ‖γ r‖^(j+1) * ‖d.homRem (U (γ r)) (γ r)‖ * ‖deriv γ r / V (γ r)‖ := by
  rw [sample_one, numerator,div_mul_eq_mul_div, mul_div_assoc,norm_mul,norm_mul,norm_pow]

/-- The exponent is 3/2 − Re β near an endpoint and 1 on a compact subarc. -/
structure Corner (κ : ℝ) (U V : ℂ → ℂ) (γ : ℝ → ℂ) (a c q D : ℝ) : Prop where
  path : Regular V γ 0 1
  exponent : 1/2 < a
  slope : 0 < c
  lo : 0 ≤ q
  hi : q < 1
  const : 0 ≤ D
  radius : ∀ r ∈ Ioo (0:ℝ) 1, ‖γ r‖ ≤ 1-c*r
  gap : ∀ r ∈ Ioo (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1, ‖U (γ r) - t * γ r‖ ≤ κ*q
  speed : ∀ r ∈ Ioo (0:ℝ) 1, ‖deriv γ r / V (γ r)‖ ≤ D * r^(a-1)

/-- On these pieces take r proportional to |z|².  The quadratic gap of the
original exterior coordinate then becomes a linear gap in r. -/
structure Infinity (κ : ℝ) (U V : ℂ → ℂ) (γ : ℝ → ℂ) (c D : ℝ) : Prop where
  path : Regular V γ 0 1
  slope : 0 < c
  const : 0 ≤ D
  radius : ∀ r ∈ Ioo (0:ℝ) 1, ‖γ r‖ ≤ 1/2
  gap : ∀ r ∈ Ioo (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1, ‖U (γ r) - t * γ r‖^2 ≤ κ^2 * (1-2*c*r)
  speed : ∀ r ∈ Ioo (0:ℝ) 1, ‖γ r‖ * ‖deriv γ r / V (γ r)‖ ≤ D

theorem Corner.estimate (h : Corner κ U V γ a c q D) (hκ : 0 < κ)
    (d : Data n) (j : ℕ) :
    ‖∫ r in Ioo (0:ℝ) 1, sample (numerator U d j) V γ 1 r‖ ≤
      (κ^n * ‖d.tail‖) * cornerWeight a c q D j := by
  refine corner_integral (n := n) (by linarith [h.exponent]) h.slope h.lo h.hi h.const
    (by positivity) ?_
  intro r hr
  have hz : ‖γ r‖ ≤ exp (-(c*r)) :=
    (h.radius r hr).trans (by linarith [Real.add_one_le_exp (-(c*r))])
  have hr' := hr.1
  have hq := h.lo
  rw [sample_norm]
  calc
    _ ≤ exp (-(c*r))^(j+1) * (((n:ℝ)+1) * (κ*q)^n * ‖d.tail‖) * (D * r^(a-1)) := by
      exact mul_le_mul
        (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hz _) (homRem_bound d _ _ (h.gap r hr))
          (norm_nonneg _) (by positivity))
        (h.speed r hr) (norm_nonneg _) (by positivity)
    _ = _ := by rw [mul_pow]; ring

theorem Infinity.exp_gap (h : Infinity κ U V γ c D) (hκ : 0 < κ)
    {r : ℝ} (hr : r ∈ Ioo (0:ℝ) 1) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    ‖U (γ r) - t * γ r‖ ≤ κ * exp (-(c*r)) := by
  apply le_of_sq_le_sq _ (by positivity)
  apply (h.gap r hr t ht).trans
  rw [mul_pow, sq (exp _), ← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg κ)
  linarith [Real.add_one_le_exp (-(c*r) + -(c*r))]

theorem Infinity.estimate (h : Infinity κ U V γ c D) (hκ : 0 < κ)
    (d : Data n) (j : ℕ) :
    ‖∫ r in Ioo (0:ℝ) 1, sample (numerator U d j) V γ 1 r‖ ≤
      (κ^n * ‖d.tail‖) * infinityWeight c D j := by
  refine infinity_integral (n := n) h.slope h.const (by positivity) ?_
  intro r hr
  rw [sample_norm,pow_succ]
  calc
    _ = ‖γ r‖^j * ‖d.homRem (U (γ r)) (γ r)‖ * (‖γ r‖ * ‖deriv γ r / V (γ r)‖) := by ring
    _ ≤ (1/2:ℝ)^j * (((n:ℝ)+1) * (κ*exp (-(c*r)))^n * ‖d.tail‖) * D := by
      exact mul_le_mul
        (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (h.radius r hr) _)
          (homRem_bound d _ _ (h.exp_gap hκ hr)) (norm_nonneg _) (by positivity))
        (h.speed r hr) (by positivity) (by positivity)
    _ = _ := by rw [mul_pow]; ring

/-- A finite piecewise path. The endpoint indices enforce actual joins. -/
inductive Chain (κ : ℝ) (U V : ℂ → ℂ) : ℂ → ℂ → Prop
  | corner {γ : ℝ → ℂ} {a c q D : ℝ} (h : Corner κ U V γ a c q D) : Chain κ U V (γ 0) (γ 1)
  | infinity {γ : ℝ → ℂ} {c D : ℝ} (h : Infinity κ U V γ c D) : Chain κ U V (γ 0) (γ 1)
  | reverse {x y : ℂ} (h : Chain κ U V x y) : Chain κ U V y x
  | join {x y z : ℂ} (h : Chain κ U V x y) (k : Chain κ U V y z) : Chain κ U V x z

/-- The same square-summable sequence works for every order and every tail. -/
theorem Chain.estimate {x y : ℂ} (h : Chain κ U V x y) (hκ : 0 < κ)
    (hU : ContinuousOn U (closedBall 0 1)) (hV : Denominator V) :
    ∃ w : ℕ → ℝ, Summable (fun j => (w j)^2) ∧
      ∀ {n : ℕ} (d : Data n) (j : ℕ) (P : ℂ → ℂ),
        (∀ z ∈ ball (0:ℂ) 1, HasDerivAt P (numerator U d j z / V z) z) →
        ∃ L : ℂ, Tendsto (fun ρ : ℝ => P (ρ*y) - P (ρ*x)) (𝓝[<] (1:ℝ)) (𝓝 L) ∧
          ‖L‖ ≤ (κ^n * ‖d.tail‖) * w j := by
  induction h with
  | @corner γ a c q D h =>
    refine ⟨cornerWeight a c q D,cornerWeight_sq_summable h.exponent c q D,?_⟩
    intro n d j P hP
    exact ⟨_,h.path.primitive_limit hV (numerator_cont hU d j) hP,h.estimate hκ d j⟩
  | @infinity γ c D h =>
    refine ⟨infinityWeight c D,infinityWeight_sq_summable c D,?_⟩
    intro n d j P hP
    exact ⟨_,h.path.primitive_limit hV (numerator_cont hU d j) hP,h.estimate hκ d j⟩
  | reverse _ ih =>
    obtain ⟨w,hw,hs⟩ := ih
    refine ⟨w,hw,?_⟩
    intro n d j P hP
    obtain ⟨L,hL,hb⟩ := hs d j P hP
    exact ⟨-L,by simpa only [neg_sub] using hL.neg,by rwa [norm_neg]⟩
  | join _ _ left right =>
    obtain ⟨u,hu,hs⟩ := left
    obtain ⟨v,hv,ht⟩ := right
    refine ⟨fun j => u j + v j,sq_summable_add hu hv,?_⟩
    intro n d j P hP
    obtain ⟨L,hL,hb⟩ := hs d j P hP
    obtain ⟨M,hM,hc⟩ := ht d j P hP
    refine ⟨L+M, (hL.add hM).congr' (Eventually.of_forall fun ρ => ?_), ?_⟩
    · dsimp
      abel
    · rw [mul_add]
      exact (norm_add_le _ _).trans (add_le_add hb hc)

end TetrationEnergy.Single.Contour

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# Summable majorants on the exterior contour

Write k = n+1 and use the reflected coordinate z = 1/w.  On the corner
pieces the distance parameter is r.  On a piece ending at infinity use
r proportional to |z|², so that |z dz| is bounded by a multiple of dr.
In these two parameters the needed Laplace integrals have shapes
a = 3/2 - d > 1/2 and a = 1, respectively.
-/
noncomputable section
namespace TetrationEnergy.Single.Contour
open Real MeasureTheory Set Filter
variable {a c D q B : ℝ} {n j : ℕ}

/-- The factor k is harmless on every piece with a fixed geometric margin. -/
theorem order_mul_pow (hq : 0 ≤ q) (h1 : q < 1) (n : ℕ) :
    ((n:ℝ)+1) * q^n ≤ (1-q)⁻¹ := by
  calc
    _ = ∑ _i ∈ Finset.range (n+1), q^n := by simp
    _ ≤ ∑ i ∈ Finset.range (n+1), q^i := by
      apply Finset.sum_le_sum
      intro i hi
      exact pow_le_pow_of_le_one hq h1.le (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
    _ ≤ ∑' i : ℕ, q^i := (summable_geometric_of_lt_one hq h1).sum_le_tsum _
      (fun i _ => pow_nonneg hq i)
    _ = _ := tsum_geometric_of_lt_one hq h1

/-- A single integral estimate, including the integrable singularity at 0. -/
theorem laplace_bound {f : ℝ → ℂ} (ha : 0 < a) (hc : 0 < c) (hB : 0 ≤ B)
    (hf : ∀ r ∈ Ioo (0:ℝ) 1, ‖f r‖ ≤ B * (r^(a-1) * exp (-(c*r)))) :
    ‖∫ r in Ioo (0:ℝ) 1, f r‖ ≤ B * ((1/c)^a * Gamma a) := by
  have hi : IntegrableOn (fun r : ℝ => r^(a-1) * exp (-(c*r))) (Ioi 0) := by
    simpa only [rpow_one,neg_mul] using
      integrableOn_rpow_mul_exp_neg_mul_rpow (by linarith : -1 < a-1) le_rfl hc
  have hn : 0 ≤ᵐ[volume.restrict (Ioi 0)] (fun r : ℝ => r^(a-1) * exp (-(c*r))) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    exact mul_nonneg (rpow_nonneg (le_of_lt hr) _) (exp_pos _).le
  calc
    _ ≤ ∫ r in Ioo (0:ℝ) 1, B * (r^(a-1) * exp (-(c*r))) := by
      apply norm_integral_le_of_norm_le ((hi.mono_set Ioo_subset_Ioi_self).const_mul B)
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
      exact hf r hr
    _ ≤ _ := by
      rw [integral_const_mul, ← integral_rpow_mul_exp_neg_mul_Ioi ha hc]
      exact mul_le_mul_of_nonneg_left
        (setIntegral_mono_set hi hn (Eventually.of_forall fun _ hr => hr.1)) hB

/-- A majorant for corners, also covering compact subarcs. -/
def cornerWeight (a c q D : ℝ) (j : ℕ) : ℝ :=
  (D * (1-q)⁻¹ * ((1/c)^a * Gamma a)) * ((j:ℝ)+1)^(-a)

/-- A majorant for pieces reaching infinity in the original coordinate. -/
def infinityWeight (c D : ℝ) (j : ℕ) : ℝ :=
  (D * exp c * (1/c)) * (1/2 : ℝ)^j

theorem cornerWeight_sq_summable (ha : 1/2 < a) (c q D : ℝ) :
    Summable (fun j : ℕ => (cornerWeight a c q D j)^2) := by
  have hs := (summable_nat_add_iff (f := fun j : ℕ => (j:ℝ)^(-a * (2:ℕ))) 1).mpr
    (Real.summable_nat_rpow.mpr (by norm_num; linarith))
  simp only [Nat.cast_add,Nat.cast_one,Real.rpow_mul_natCast (by positivity : (0:ℝ) ≤ (_:ℕ)+1)] at hs
  simp only [cornerWeight,mul_pow]
  exact hs.mul_left _

theorem infinityWeight_sq_summable (c D : ℝ) :
    Summable (fun j : ℕ => (infinityWeight c D j)^2) := by
  have hs := summable_geometric_of_lt_one (by norm_num : 0 ≤ (1/2:ℝ)^2) (by norm_num)
  refine (hs.mul_left ((D * exp c * (1/c))^2)).congr ?_
  intro j
  rw [infinityWeight,mul_pow (D * exp c * (1/c)), ← pow_mul, ← pow_mul (1/2:ℝ), Nat.mul_comm]

theorem sq_summable_add {u v : ℕ → ℝ}
    (hu : Summable fun j => (u j)^2) (hv : Summable fun j => (v j)^2) :
    Summable fun j => (u j + v j)^2 := by
  apply ((hu.add hv).mul_left 2).of_nonneg_of_le (fun _ => sq_nonneg _)
  intro j
  nlinarith [sq_nonneg (u j - v j)]

/-- Discount the order and integrate the frequency at a corner. -/
theorem corner_integral {f : ℝ → ℂ}
    (ha : 0 < a) (hc : 0 < c) (hq : 0 ≤ q) (h1 : q < 1) (hD : 0 ≤ D) (hB : 0 ≤ B)
    (hf : ∀ r ∈ Ioo (0:ℝ) 1, ‖f r‖ ≤
      B * D * (((n:ℝ)+1) * q^n) * (r^(a-1) * exp (-(c*r))^(j+1))) :
    ‖∫ r in Ioo (0:ℝ) 1, f r‖ ≤ B * cornerWeight a c q D j := by
  have hpos : 0 < (j:ℝ)+1 := by positivity
  have hm : 0 ≤ 1-q := sub_nonneg.mpr h1.le
  calc
    _ ≤ B * D * (1-q)⁻¹ * ((1/(c*((j:ℝ)+1)))^a * Gamma a) := by
      apply laplace_bound ha (mul_pos hc hpos) (by positivity)
      intro r hr
      apply (hf r hr).trans
      rw [← Real.exp_nat_mul,Nat.cast_add,Nat.cast_one,
        show ((j:ℝ)+1) * -(c*r) = -(c*((j:ℝ)+1)*r) by ring]
      have hr' := hr.1
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (order_mul_pow hq h1 n) (by positivity)) (by positivity)
    _ = _ := by
      rw [show 1 / (c * ((j:ℝ)+1)) = (1/c) * ((j:ℝ)+1)⁻¹ by field_simp,
        Real.mul_rpow (by positivity) (by positivity),Real.inv_rpow (by positivity),
        cornerWeight,Real.rpow_neg hpos.le]
      ring

/-- The extra exp(c) lets the Laplace integral cancel n+1 exactly, even for n = 0. -/
theorem infinity_integral {f : ℝ → ℂ} (hc : 0 < c) (hD : 0 ≤ D) (hB : 0 ≤ B)
    (hf : ∀ r ∈ Ioo (0:ℝ) 1, ‖f r‖ ≤
      B * D * ((n:ℝ)+1) * (1/2:ℝ)^j * exp (-(c*r))^n) :
    ‖∫ r in Ioo (0:ℝ) 1, f r‖ ≤ B * infinityWeight c D j := by
  have hpos : 0 < (n:ℝ)+1 := by positivity
  calc
    _ ≤ B * D * ((n:ℝ)+1) * (1/2:ℝ)^j * exp c *
        ((1/(c*((n:ℝ)+1)))^(1:ℝ) * Gamma 1) := by
      apply laplace_bound zero_lt_one (mul_pos hc hpos) (by positivity)
      intro r hr
      apply (hf r hr).trans
      rw [sub_self,Real.rpow_zero,one_mul,mul_assoc _ (exp c), ← Real.exp_add,
        ← Real.exp_nat_mul]
      apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
      nlinarith [mul_le_mul_of_nonneg_left hr.2.le hc.le]
    _ = _ := by
      rw [Real.rpow_one,Gamma_one,infinityWeight]
      field_simp

end TetrationEnergy.Single.Contour

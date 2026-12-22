import TetrationEnergy.Single.ComplexSeam

/-! The complex Taylor remainder, also homogenized at infinity.
All estimates use only L² on the real unit interval. -/
noncomputable section
namespace TetrationEnergy.Single
open Jets Set MeasureTheory Filter Topology
open scoped RealInnerProductSpace
variable {n : ℕ}

def Data.homRem (d : Data n) (U z : ℂ) : ℂ :=
  ∑ j : Fin (n+1), (moment d.tail j : ℂ) * U^j.val * z^(n-j.val)

theorem tail_integrable (v : H) : IntervalIntegrable v volume (0:ℝ) 1 :=
  (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).2
    ((Lp.memLp v).integrable (by norm_num))

theorem homRem_integral (d : Data n) (U z : ℂ) :
    d.homRem U z = ((n:ℂ)+1) * ∫ t in (0:ℝ)..1, (U - t*z)^n * d.tail t := by
  let F := fun j : Fin (n+1) => fun t : ℝ =>
    (((n:ℂ)+1) * (n.choose j.val : ℂ) * (-1:ℂ)^(n-j.val) * U^j.val * z^(n-j.val)) *
      ↑(t^(n-j.val) * d.tail t)
  have hi (j : Fin (n+1)) (_ : j ∈ Finset.univ) : IntervalIntegrable (F j) volume 0 1 := by
    apply IntervalIntegrable.const_mul
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one]
    exact (show IntegrableOn (fun t => t^(n-j.val)*d.tail t) (Icc (0:ℝ) 1) volume from
      (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mp
      ((tail_integrable d.tail).continuousOn_mul (by fun_prop))).ofReal
  symm
  calc
    _ = ∫ t in (0:ℝ)..1, ∑ j : Fin (n+1), F j t := by
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro t _
      dsimp only
      rw [sub_eq_add_neg,add_pow,Finset.sum_range,Finset.sum_mul,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      simp only [F, neg_eq_neg_one_mul ((t:ℂ)*z), mul_pow, Complex.ofReal_mul, Complex.ofReal_pow]
      ring
    _ = _ := by
      rw [intervalIntegral.integral_finsetSum hi, Data.homRem]
      apply Finset.sum_congr rfl
      intro j _
      unfold F moment
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal, mono_pair]
      push_cast
      ring

theorem tail_norm_integral (v : H) : (∫ t in (0:ℝ)..1, ‖v t‖) ≤ ‖v‖ := by
  let u : H := (Lp.memLp v).norm.toLp _
  have he : ‖u‖ = ‖v‖ := by unfold u; rw [Lp.norm_toLp,eLpNorm_norm,Lp.norm_def]
  have ho : ‖mon 0‖ = 1 := by
    have h := mass_one
    rw [real_inner_self_eq_norm_sq] at h
    nlinarith [norm_nonneg (mon 0)]
  have hi : (∫ t in (0:ℝ)..1, ‖v t‖) = ⟪mon 0,u⟫ := by
    rw [mono_pair,intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc,
      ← integral_Icc_eq_integral_Ioc]
    apply integral_congr_ae
    filter_upwards [(Lp.memLp v).norm.coeFn_toLp] with t ht
    simp only [pow_zero,one_mul,u,ht]
  rw [hi]
  exact (le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans_eq (by rw [ho,he,one_mul]))

theorem homRem_bound (d : Data n) (U z : ℂ) {R : ℝ}
    (h : ∀ t ∈ Icc (0:ℝ) 1, ‖U - t*z‖ ≤ R) :
    ‖d.homRem U z‖ ≤ ((n:ℝ)+1) * R^n * ‖d.tail‖ := by
  have hR := (norm_nonneg _).trans (h 0 (left_mem_Icc.mpr zero_le_one))
  have hi : IntervalIntegrable (fun t : ℝ => (d.tail t : ℂ)) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one]
    exact ((Lp.memLp d.tail).integrable (by norm_num)).ofReal
  have hk := hi.continuousOn_mul (show ContinuousOn (fun t : ℝ => (U-t*z)^n)
      (uIcc 0 1) by fun_prop)
  rw [homRem_integral,norm_mul, ← Complex.ofReal_natCast, ← Complex.ofReal_one,
    ← Complex.ofReal_add,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity),mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine (intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans ?_
  have h' := mul_le_mul_of_nonneg_left (tail_norm_integral d.tail) (pow_nonneg hR n)
  rw [← intervalIntegral.integral_const_mul] at h'
  refine le_trans ?_ h'
  apply intervalIntegral.integral_mono_on zero_le_one hk.norm
    ((tail_integrable d.tail).norm.const_mul _)
  intro t ht
  rw [norm_mul,norm_pow,Complex.norm_real]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (h t ht) n) (norm_nonneg _)

theorem rem_bound (d : Data n) (z : ℂ) {R : ℝ}
    (h : ∀ t ∈ Icc (0:ℝ) 1, ‖z - t‖ ≤ R) :
    ‖d.B z - d.A z‖ ≤ ((n:ℝ)+1) * R^n * ‖d.tail‖ := by
  simpa [Data.homRem, Data.B] using homRem_bound d z 1 (R := R) (by simpa using h)

end TetrationEnergy.Single

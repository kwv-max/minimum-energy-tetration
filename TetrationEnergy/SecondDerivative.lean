import TetrationEnergy.RealScale
import TetrationEnergy.DiskParseval

set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.RealScale
open MeasureTheory Filter Topology Set Disk

/-- 2차 미분이 테일러 계수에 곱하는 인자. -/
theorem coeff_second (G : ℂ → ℂ) (x : ℂ) (i : ℕ) :
    ‖Disk.coeff (deriv (deriv G)) x i‖ =
      ((i : ℝ) + 1) * ((i : ℝ) + 2) * ‖Disk.coeff G x (i+2)‖ := by
  have hid : iteratedDeriv (i+2) G x = iteratedDeriv i (deriv (deriv G)) x := by
    rw [iteratedDeriv_succ', iteratedDeriv_succ']
  unfold Disk.coeff
  rw [hid, norm_mul, norm_mul, norm_inv, norm_inv, Complex.norm_natCast, Complex.norm_natCast,
    Nat.factorial_succ, Nat.factorial_succ]
  push_cast
  have hn : (0 : ℝ) < (i.factorial : ℝ) := by positivity
  have h₁ : (0 : ℝ) < (i : ℝ) + 1 := by positivity
  have h₂ : (0 : ℝ) < (i : ℝ) + 2 := by positivity
  rw [show (i : ℝ) + 1 + 1 = i + 2 by ring]
  field_simp

private theorem weight (i : ℕ) (Y a : ℝ) :
    ((↑(i+2) : ℝ) ^ 4) * (a * Y ^ (i+2)) ^ 2 ≤
      4 * Y ^ 4 * ((((i : ℝ)+1) * (i+2) * a) * Y ^ i) ^ 2 := by
  have h : (i : ℝ) + 2 ≤ 2 * (i + 1) := by linarith [Nat.cast_nonneg (α := ℝ) i]
  push_cast
  have h' := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h 2)
    (sq_nonneg (((i : ℝ)+2) * a * Y^(i+2)))
  simp only [pow_add] at h' ⊢
  ring_nf at h' ⊢
  exact h'

variable (M : RealMultiOrderModel ℝ)

/-- 실제 G의 정규화 도함수와 모형의 노름을 연결한다. -/
structure Represents (G : ℂ → ℂ) : Prop where
  int : ∀ j, IntegrableOn (fun x : ℝ => ‖Disk.coeff G x j‖ ^ 2) (Icc 0 1)
  norm : ∀ j, M.derivNorm M.kneser j ^ 2 =
    ∫ x : ℝ in Icc 0 1, ‖Disk.coeff G x j‖ ^ 2

/-- 각 중심의 원판에서 2차 도함수가 정칙이고 같은 상한을 가진다. -/
def SecondBound (G : ℂ → ℂ) (B : ℝ) : Prop :=
  ∀ x ∈ Icc (0 : ℝ) 1,
    DifferentiableOn ℂ (deriv (deriv G)) (Metric.ball (x : ℂ) M.Y) ∧
    ∀ z ∈ Metric.ball (x : ℂ) M.Y, ‖deriv (deriv G) z‖ ≤ B

/-- 특정 함수 모형 없이 유한 개의 실제 미분 노름에 직접 적용한다. -/
theorem disk_energy {G : ℂ → ℂ} {B Y : ℝ} (hy : 0 < Y)
    (hb : ∀ x ∈ Icc (0:ℝ) 1, DifferentiableOn ℂ (deriv (deriv G)) (Metric.ball (x:ℂ) Y) ∧
      ∀ z ∈ Metric.ball (x:ℂ) Y, ‖deriv (deriv G) z‖ ≤ B)
    (hint : ∀ j, IntegrableOn (fun x : ℝ => ‖Disk.coeff G x j‖ ^ 2) (Icc 0 1))
    (k : ℕ) (v : ℕ → ℝ)
    (hn : ∀ i, i < k → v i ^ 2 = ∫ x : ℝ in Icc 0 1, ‖Disk.coeff G x (i+1)‖ ^ 2) :
    (∑ i ∈ Finset.range k, (↑(i+1):ℝ)^4 * (v i * Y ^ (i+1))^2) ≤
      (v 0 * Y)^2 + 4 * Y^4 * B^2 := by
  cases k with
  | zero => simp only [Finset.range_zero, Finset.sum_empty]; positivity
  | succ k =>
    rw [Finset.sum_range_succ']
    simp only [Nat.zero_add, Nat.cast_one, one_pow, one_mul, pow_one]
    rw [add_comm]
    apply add_le_add le_rfl
    let w (i : ℕ) (x : ℝ) := (↑(i+2) : ℝ) ^ 4 * (‖Disk.coeff G x (i+2)‖ * Y ^ (i+2)) ^ 2
    have hi (i : ℕ) : IntegrableOn (w i) (Icc (0 : ℝ) 1) := by
      simp only [w, mul_pow]
      exact ((hint (i+2)).mul_const _).const_mul _
    have he (i : ℕ) (hi : i < k) : (∫ x : ℝ in Icc 0 1, w i x) =
        (↑(i+2) : ℝ)^4 * (v (i+1) * Y ^ (i+2))^2 := by
      simp only [w, mul_pow, integral_const_mul, integral_mul_const, hn (i+1) (Nat.succ_lt_succ hi)]
    have hw (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) :
        ∑ i ∈ Finset.range k, w i x ≤ 4 * Y ^ 4 * B ^ 2 := by
      have hd := disk_bound hy (hb x hx).1 (hb x hx).2 k
      apply le_trans _ (mul_le_mul_of_nonneg_left hd (show 0 ≤ 4 * Y ^ 4 by positivity))
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i _
      rw [coeff_second]
      exact weight _ _ _
    have hsum := setIntegral_mono_on (integrable_finsetSum (Finset.range k) (fun i _ => hi i))
      (integrableOn_const (s := Icc (0 : ℝ) 1) (C := 4 * Y ^ 4 * B ^ 2) (by simp [Real.volume_Icc]))
      measurableSet_Icc hw
    rw [integral_finsetSum _ (fun i _ => hi i), setIntegral_const] at hsum
    apply le_trans _ (show (∑ i ∈ Finset.range k, ∫ x : ℝ in Icc 0 1, w i x) ≤ 4 * Y^4 * B^2 by
      simpa [Measure.real, Real.volume_Icc] using hsum)
    exact le_of_eq (Finset.sum_congr rfl (fun i h => (he i (Finset.mem_range.mp h)).symm))

theorem energy_of_second {G : ℂ → ℂ} {B : ℝ} (rep : Represents M G)
    (hb : SecondBound M G B) (k : ℕ) :
    M.quadEnergy k M.invY M.kneser ≤
      (M.derivNorm M.kneser 1 * M.Y) ^ 2 + 4 * M.Y ^ 4 * B ^ 2 := by
  rw [quadEnergy_eq, show M.invY⁻¹ = M.Y from M.inv_Y_eq]
  exact disk_energy M.Y_pos hb rep.int k (fun i => M.derivNorm M.kneser (i+1))
    (fun i _ => rep.norm (i+1))

theorem tendsto_of_second {G : ℂ → ℂ} {B : ℝ} (rep : Represents M G)
    (hb : SecondBound M G B) (r : ℕ → ℝ) (g : ℕ → M.Fn)
    (T : M.Transfer) (hp : ∀ k, M.k0 ≤ k → M.PointBound k (g k))
    (hlog : ∀ k, M.k0 ≤ k → M.logScale k = Real.log (k : ℝ))
    (hmin : ∀ k, M.k0 ≤ k → IsLeastScale M k (r k) (g k))
    (herr : ∀ k, M.k0 ≤ k → 0 ≤ M.supErr (g k)) :
    Tendsto (fun k => M.supErr (g k)) atTop (𝓝 0) := by
  apply leastScale_tendsto M r g T hp hlog hmin _ herr
  let C := (M.derivNorm M.kneser 1 * M.Y) ^ 2 + 4 * M.Y ^ 4 * B ^ 2
  have ht : Tendsto (fun k : ℕ => Real.log (k : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually (eventually_ge_atTop (max 1 C))] with k hk
  obtain ⟨h₁, h₂⟩ := max_le_iff.mp hk
  exact (energy_of_second M rep hb k).trans (h₂.trans (le_self_pow₀ h₁ (by decide : (2 : ℕ) ≠ 0)))

end TetrationEnergy.RealScale

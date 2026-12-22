import TetrationEnergy.JetImage

/-! 모멘트 부등식에서 상수항을 포함한 절단 다항식의 원판 상한까지. -/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Jets
open Set RealScale
open scoped RealInnerProductSpace

private theorem inv_square (n : ℕ) :
    ∑ i ∈ Finset.range n, 1 / ((i:ℝ)+1)^2 ≤ 2 - 2/((n:ℝ)+1) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Finset.sum_range_succ, Nat.cast_succ]
    apply (add_le_add ih (le_refl _)).trans
    field_simp
    nlinarith [Nat.cast_nonneg (α := ℝ) n]

theorem sum_bound (n : ℕ) (b : ℕ → ℝ) (u T : ℝ) (ht : 0 < T)
    (h : ∑ i ∈ Finset.range n, ((i:ℝ)+1)^2 * (b i)^2 ≤ 2*(1+u^2)*T^2) :
    ∑ i ∈ Finset.range n, b i ≤ (2 + u^2)*T := by
  have hx (i : ℕ) : 2*T*b i ≤ ((i:ℝ)+1)^2 * (b i)^2 + T^2*(1/((i:ℝ)+1)^2) := by
    field_simp
    nlinarith [sq_nonneg (((i:ℝ)+1)^2*b i - T)]
  have hs := Finset.sum_le_sum (s := Finset.range n) (fun i _ => hx i)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hs
  have hh := (inv_square n).trans (sub_le_self _ (by positivity))
  have h' := hs.trans (add_le_add h (mul_le_mul_of_nonneg_left hh (sq_nonneg T)))
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 2*T)
  linarith

variable {k : ℕ}

/-- g(0)=1인 원시함수의 점값. 두 커널의 차는 거의 모든 곳에서 (0,t]의 지시함수다. -/
def primitive (u : Space k) (t : ℝ) := 1 + (pairing k 0 (K t) u - pairing k 0 (K 0) u)

theorem primitive_bound (u : Space k) (m : ℝ) :
    |primitive u m| ≤ 1 + 2*‖entry k 0 u‖ := by
  have ht (x : ℝ) : |pairing k 0 (K x) u| ≤ ‖entry k 0 u‖ :=
    (abs_real_inner_le_norm (K x) (entry k 0 u)).trans
      (mul_le_of_le_one_left (norm_nonneg _) (norm_K x))
  unfold primitive
  apply (abs_add_le _ _).trans
  rw [abs_one, two_mul]
  exact add_le_add le_rfl ((abs_sub _ _).trans (add_le_add (ht m) (ht 0)))

def taylor (u : Space k) (m : ℝ) : ℕ → ℂ
  | 0 => ↑(primitive u m)
  | i+1 => ↑(traceAt k i m u / ((i+1).factorial : ℝ))

variable (M : RealMultiOrderModel ℝ) {L m : ℝ}

theorem low_sum {g : M.Fn} (h : M.LowBound k g) :
    ∑ i ∈ Finset.range (k-1), ((i:ℝ)+1)^2 * (M.taylorCoeff g (i+1))^2 ≤
    2*(1+M.invY^2)*(M.logScale k)^2 := by
  unfold RealMultiOrderModel.LowBound sum1To at h
  rw [RealScale.sum_eq] at h
  have e : (∑ i ∈ Finset.range (k-1), ((i:ℝ)+1)^2 * (M.taylorCoeff g (i+1))^2) =
      ∑ i ∈ Finset.range (k-1), OrderedField.mul
        (OrderedField.sq (OrderedField.ofNat (i+1))) (OrderedField.sq (M.taylorCoeff g (i+1))) := by
    apply Finset.sum_congr rfl
    intro i _
    rw [RealScale.cast_eq, Nat.cast_succ, pow_two, pow_two]
    rfl
  rw [e, pow_two, pow_two, show (2:ℝ) = 1+1 by norm_num]
  exact h

theorem first_bound (R : Realization M k L m) {g : M.Fn} (hg : M.admissible k g)
    (hk : 3 ≤ k) (he : M.quadEnergy k M.invY g ≤ M.logScale k * M.logScale k) :
    ‖entry k 0 (R.jets g)‖ ≤ M.invY * M.logScale k := by
  rw [quadEnergy_eq, show M.invY⁻¹ = M.Y from M.inv_Y_eq] at he
  have h0 := Finset.single_le_sum (s := Finset.range k)
    (f := fun i : ℕ => (↑(i+1):ℝ)^4 * (M.derivNorm g (i+1) * M.Y^(i+1))^2)
    (fun _ _ => by positivity) (Finset.mem_range.mpr (by omega : 0 < k))
  have h := h0.trans he
  rw [R.norm_eq g hg 0 (by omega)] at h
  simp only [Nat.zero_add, Nat.cast_one, Nat.factorial_one, div_one, pow_one, one_pow, one_mul] at h
  have hp : 0 < M.logScale k := M.logScale_pos k hk
  have hy : 0 < M.Y := M.Y_pos
  have hi : M.Y * M.invY = 1 := M.Y_inv
  apply le_of_mul_le_mul_left _ hy
  rw [← mul_assoc, hi, one_mul, mul_comm M.Y]
  exact le_of_sq_le_sq (by rw [pow_two (M.logScale k)]; exact h) hp.le

def budget := 4 + 2*M.invY + M.invY^2

theorem taylor_bound (R : Realization M k L m) {g : M.Fn} (hg : M.admissible k g)
    (hk : 3 ≤ k) (hlog : M.logScale k = Real.log k)
    (he : M.quadEnergy k M.invY g ≤ M.logScale k * M.logScale k) (hx : M.LowBound k g) :
    ∑ j ∈ Finset.range k, ‖taylor (R.jets g) m j‖ * M.Y^j ≤ budget M * Real.log k := by
  have hp : 0 < M.logScale k := M.logScale_pos k hk
  have ht := sum_bound (k-1) (fun i => M.taylorCoeff g (i+1)) M.invY (M.logScale k) hp
    (low_sum M hx)
  have h1 : 1 ≤ 2*M.logScale k := by
    have h2 : (2:ℝ) ≤ k := by exact_mod_cast (show 2 ≤ k by omega)
    have h3 := inv_anti₀ (by norm_num : (0:ℝ) < 2) h2
    rw [hlog]
    linarith [Real.one_sub_inv_le_log_of_pos (by linarith : 0 < (k:ℝ))]
  have hf := first_bound M R hg hk he
  have h0 := primitive_bound (R.jets g) m
  rw [show Finset.range k = Finset.range ((k-1)+1) by rw [Nat.sub_add_cancel (by omega : 1 ≤ k)],
    Finset.sum_range_succ']
  have hc : (∑ i ∈ Finset.range (k-1), ‖taylor (R.jets g) m (i+1)‖ * M.Y^(i+1)) =
      ∑ i ∈ Finset.range (k-1), M.taylorCoeff g (i+1) := by
    apply Finset.sum_congr rfl
    intro i hi
    have hi' := Finset.mem_range.mp hi
    rw [R.point_eq g hg i (by omega), taylor, Complex.norm_real, Real.norm_eq_abs, abs_div,
      abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (i+1).factorial)]
  rw [hc,taylor,Complex.norm_real,Real.norm_eq_abs,pow_zero,mul_one,← hlog]
  unfold budget
  linarith

end TetrationEnergy.Jets

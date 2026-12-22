import TetrationEnergy.SectorTransfer

/-! 이차 장벽이 결정하는 닫힌 부채꼴. 부호가 있는 반지름 s로 양쪽 모서리를 함께 쓴다. -/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Sector
open RealScale Set Metric

def wedge (P d : ℂ) (s : ℝ) : Set ℂ :=
  {z | ‖z-P‖ ≤ |s| ∧ 0 ≤ (barrier P d z).re ∧ 0 ≤ s * (z-P).im}

def line (P : ℂ) (s t : ℝ) : ℂ := P + Complex.I * ↑(s*t)

theorem line_weight (P d : ℂ) (s t : ℝ) :
    (barrier P d (line P s t)).re = d.re * (s*t)^2 := by
  have he : line P s t = P - Complex.I * ↑(-(s*t)) := by simp [line, sub_eq_add_neg]
  rw [he, vertical_barrier, neg_sq]

theorem line_inside (P d : ℂ) {s t : ℝ} (hd : 0 < d.re) (ht : t ∈ Icc (0:ℝ) 1) :
    line P s t ∈ wedge P d s := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [line, add_sub_cancel_left, norm_mul, Complex.norm_I, one_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]
    exact mul_le_of_le_one_right (abs_nonneg s) ht.2
  · rw [line_weight]; positivity
  · simp only [line, add_sub_cancel_left, Complex.I_mul_im, Complex.ofReal_re, ← mul_assoc]
    exact mul_nonneg (mul_self_nonneg s) ht.1

theorem closed_wedge (P d : ℂ) (s : ℝ) : IsClosed (wedge P d s) := by
  simp only [wedge, setOf_and]
  exact (isClosed_le (by fun_prop) continuous_const).inter
    ((isClosed_le continuous_const (by unfold barrier; fun_prop)).inter
      (isClosed_le continuous_const (by fun_prop)))

theorem bounded_wedge (P d : ℂ) (s : ℝ) : Bornology.IsBounded (wedge P d s) := by
  apply (isBounded_closedBall (x := P) (r := |s|)).subset
  exact fun z hz => mem_closedBall.mpr (by rw [dist_eq_norm]; exact hz.1)

/-- 두 접선의 방향으로의 투영을 곱한 항등식. -/
theorem wall_identity (P d z : ℂ) :
    (barrier P d z).re + d.re * ‖z-P‖^2 = 2 * (z-P).im * (d*(z-P)).im := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  unfold barrier
  simp only [pow_two, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im]
  ring

theorem edge_or_arc {P d z : ℂ} {s : ℝ} (hd : 0 < d.re) (hs : s ≠ 0)
    (hz : z ∈ frontier (wedge P d s)) :
    (barrier P d z).re ≤ 0 ∨ ‖z-P‖ = |s| := by
  have hx : z ∈ wedge P d s := (closed_wedge P d s).closure_eq ▸ (frontier_subset_closure hz)
  by_cases hw : (barrier P d z).re ≤ 0
  · exact Or.inl hw
  right
  apply hx.1.eq_or_lt.resolve_right
  intro hi
  have ht : 0 < s * (z-P).im := by
    apply hx.2.2.lt_of_ne
    intro he
    have h0 := (mul_eq_zero.mp he.symm).resolve_left hs
    have he' := wall_identity P d z
    rw [h0, mul_zero, zero_mul] at he'
    exact hw (by linarith [mul_nonneg hd.le (sq_nonneg ‖z-P‖)])
  let V := {w : ℂ | ‖w-P‖ < |s| ∧ 0 < (barrier P d w).re ∧ 0 < s*(w-P).im}
  have ho : IsOpen V := by
    simp only [V, setOf_and]
    exact (isOpen_lt (by fun_prop) continuous_const).inter
      ((isOpen_lt continuous_const (by unfold barrier; fun_prop)).inter
        (isOpen_lt continuous_const (by fun_prop)))
  have hv : V ⊆ wedge P d s := fun _ h => ⟨h.1.le, h.2.1.le, h.2.2.le⟩
  exact hz.2 (interior_maximal hv ho (show z ∈ V from ⟨hi,lt_of_not_ge hw,ht⟩))

theorem weight_cap {P d z : ℂ} {s : ℝ} (hz : z ∈ wedge P d s) :
    (barrier P d z).re ≤ ‖d‖ * s^2 := by
  apply (Complex.re_le_norm _).trans
  unfold barrier
  rw [norm_mul, norm_neg, norm_pow]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  simpa only [sq_abs] using pow_le_pow_left₀ (norm_nonneg _) hz.1 2

def expMap (L : ℝ) (z : ℂ) := Complex.exp (L*z)
def poly (k : ℕ) (m : ℂ) (c : ℕ → ℂ) (z : ℂ) :=
  ∑ j ∈ Finset.range k, c j * (z-m)^j
def defect (k : ℕ) (m : ℂ) (c : ℕ → ℂ) (L : ℝ) (z : ℂ) :=
  poly k m c (expMap L z) - L * expMap L z * poly k m c z

theorem defect_diff (k : ℕ) (m : ℂ) (c : ℕ → ℂ) (L : ℝ) :
    Differentiable ℂ (defect k m c L) := by
  unfold defect poly expMap
  fun_prop

theorem poly_bound {m z : ℂ} {Y : ℝ} (hz : ‖z-m‖ ≤ Y) (k : ℕ) (c : ℕ → ℂ) :
    ‖poly k m c z‖ ≤ ∑ j ∈ Finset.range k, ‖c j‖ * Y^j := by
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro i _
  rw [norm_mul, norm_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hz i) (norm_nonneg _)

theorem defect_bound {k : ℕ} {m z : ℂ} {Y L A : ℝ} {c : ℕ → ℂ}
    (hz : ‖z-m‖ ≤ Y) (hf : ‖expMap L z-m‖ ≤ Y)
    (ha : ∑ j ∈ Finset.range k, ‖c j‖ * Y^j ≤ A) :
    ‖defect k m c L z‖ ≤ A + |L| * (Y + ‖m‖) * A := by
  have h₁ := (poly_bound hz k c).trans ha
  have h₂ := (poly_bound hf k c).trans ha
  have he : ‖expMap L z‖ ≤ Y + ‖m‖ := (norm_le_norm_sub_add _ _).trans (add_le_add hf le_rfl)
  apply (norm_sub_le _ _).trans
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact add_le_add h₂ (mul_le_mul (mul_le_mul_of_nonneg_left he (abs_nonneg _))
    h₁ (norm_nonneg _) (mul_nonneg (abs_nonneg _) ((norm_nonneg _).trans he)))

end TetrationEnergy.Sector

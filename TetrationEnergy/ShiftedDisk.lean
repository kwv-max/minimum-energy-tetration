import TetrationEnergy.SectorTransfer

/-! Geometry of disks with a real center c and boundary point m + iY. -/
set_option autoImplicit false
namespace TetrationEnergy.ShiftedDisk

theorem margin (m Y c x y : ℝ) :
    (m-c)^2+Y^2 - ((x-c)^2+y^2) =
      (m^2+Y^2 - (x^2+y^2)) + 2*c*(x-m) := by ring

theorem covers_cap {m Y c x y : ℝ} (hc : 0 ≤ c) (hx : m ≤ x)
    (hb : x^2+y^2 ≤ m^2+Y^2) :
    (x-c)^2+y^2 ≤ (m-c)^2+Y^2 := by
  rw [← sub_nonneg, margin]
  exact add_nonneg (sub_nonneg.mpr hb) (mul_nonneg (by positivity) (sub_nonneg.mpr hx))

theorem open_arc {m Y c x y : ℝ} (hc : 0 < c) (hx : m < x)
    (hb : x^2+y^2 = m^2+Y^2) :
    (x-c)^2+y^2 < (m-c)^2+Y^2 := by
  rw [← sub_pos, margin, hb, sub_self, zero_add]
  exact mul_pos (by positivity) (sub_pos.mpr hx)

/-- Directional scalar products for -i and -i * L * (m+iY). -/
theorem inward {m Y c L : ℝ} (hc : 0 < c) (hL : 0 < L) (hY : 0 < Y) :
    (m-c)*0 + Y*(-1) < 0 ∧ (m-c)*(L*Y) - Y*(L*m) < 0 := by
  have h : (m-c)*(L*Y) - Y*(L*m) = -(L*Y*c) := by ring
  rw [h]
  exact ⟨by linarith, neg_neg_of_pos (by positivity)⟩

/-- In coordinates rotated to the bisector, a sector of slope t is
    sent strictly inside itself by z -> z - a*z^2 near its vertex.
    This is the signed margin to the upper ray on both halves. -/
theorem bent_margin (a t x y : ℝ) :
    t*(x-a*(x^2-y^2))-(y-2*a*x*y) =
    (t*x-y)*(1-a*(t*x+y)*t-2*a*x) + a*t*(1+t^2)*x^2 := by ring

theorem bent_inside {a t x y : ℝ} (ha : 0 < a) (ht : 0 < t)
    (hy : y ≤ t*x) (hs : 2*a*x*(1+t^2) ≤ 1) :
    a*t*(1+t^2)*x^2 ≤ t*(x-a*(x^2-y^2))-(y-2*a*x*y) := by
  rw [bent_margin]
  have h := mul_le_mul_of_nonneg_left hy (show 0 ≤ a*t by positivity)
  exact le_add_of_nonneg_left (mul_nonneg (sub_nonneg.mpr hy) (by linarith [h]))

/-- Finite square-weighted series, with a nonnegative exact remainder. -/
private def remSq (n : ℕ) (r : ℝ) : ℝ :=
  ((n:ℝ)+1)^2*(1-r)^2 + 2*((n:ℝ)+1)*r*(1-r) + r*(1+r)

theorem square_series_identity (n : ℕ) (r : ℝ) :
    (1-r)^3 * (∑ j ∈ Finset.range n, ((j:ℝ)+1)^2 * r^j)
      + r^n * remSq n r = 1+r := by
  induction n with
  | zero => simp [remSq]; ring
  | succ n ih =>
    rw [Finset.sum_range_succ, pow_succ]
    refine Eq.trans ?_ ih
    unfold remSq
    push_cast
    ring

theorem square_growth_disk (n : ℕ) (a : ℕ → ℂ) (z : ℂ) {C : ℝ} (hc : 0 ≤ C)
    (hz : ‖z‖ < 1) (ha : ∀ j < n, ‖a j‖ ≤ C * ((j:ℝ)+1)^2) :
    (1-‖z‖)^3 * ‖∑ j ∈ Finset.range n, a j * z^j‖ ≤ 2*C := by
  have hsum : ‖∑ j ∈ Finset.range n, a j * z^j‖ ≤
      C * ∑ j ∈ Finset.range n, ((j:ℝ)+1)^2 * ‖z‖^j := by
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj => ?_
    rw [norm_mul, norm_pow, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (ha j (Finset.mem_range.mp hj)) (by positivity)
  have hm : 0 ≤ 1-‖z‖ := by linarith
  have hr : 0 ≤ ‖z‖^n * remSq n ‖z‖ := by unfold remSq; positivity
  have h := square_series_identity n ‖z‖
  apply (mul_le_mul_of_nonneg_left hsum (pow_nonneg hm 3)).trans
  rw [mul_left_comm, mul_comm 2 C]
  exact mul_le_mul_of_nonneg_left (by linarith) hc

end TetrationEnergy.ShiftedDisk

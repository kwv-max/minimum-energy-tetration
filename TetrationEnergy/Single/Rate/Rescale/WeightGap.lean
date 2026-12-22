import TetrationEnergy.Single.Rate.Rescale.WeightWindow
import TetrationEnergy.Single.Rate.Fourier.PairQuotient

/-! The vanishing order at zero gains an additional power of the order under
the weighted supremum. The common scale of the resulting bound is
(n+1) raised to the power −2(ν−1). -/

set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Rate
open Set Real Metric Filter Topology
open scoped ComplexConjugate

variable {T p ν L d : ℝ} {X S H : ℂ → ℂ} {n : ℕ} {w : ℂ}

private theorem radial_decay (hp : 0 < p) (hw : w ∈ disk) (n : ℕ) :
    (depth w)^p * Real.exp (-((n : ℝ)+1) * (depth w/2)) ≤ (2*p)^p * decay p n := by
  let N := (n : ℝ)+1
  have hN : 0 < N := by unfold N; positivity
  let y := N * depth w / (2*p)
  have h₀ : y * Real.exp (-y) ≤ 1 :=
    (Real.mul_exp_neg_le_exp_neg_one y).trans (Real.exp_le_one_iff.mpr (by norm_num))
  have h₁ : depth w * Real.exp (-y) ≤ 2*p / N := by
    rw [le_div_iff₀ hN]
    calc
      _ = 2*p * (y * Real.exp (-y)) := by unfold y; field_simp
      _ ≤ _ := mul_le_of_le_one_right (by positivity) h₀
  have hd := depth_pos hw
  have he : -((n : ℝ)+1) * (depth w/2) = -y * p := by unfold y N; field_simp
  rw [he, Real.exp_mul, ← Real.mul_rpow hd.le (Real.exp_pos _).le]
  refine (Real.rpow_le_rpow (by positivity) h₁ hp.le).trans_eq ?_
  rw [Real.div_rpow (by positivity) hN.le, decay, Real.rpow_neg (by positivity), div_eq_mul_inv]

theorem weighted_difference (hx : DiskGeometry T d X) (hL : 0 < L)
    (hs : Profile L T d X H S) (hp : 1 < p) :
    ∃ C : ℝ, 0 < C ∧ ∀ {n : ℕ} (v : Data n), v.Glued L → ∀ w ∈ disk,
      window T p w * ‖first X S v w - second L X S v w‖ ≤
        C * gauge L T X S n v * decay p n := by
  have hpos := zero_lt_one.trans hp
  refine ⟨(2*p)^p * √2, by positivity, ?_⟩
  intro n v hg w hw
  have he := difference_bound_exp hx hL hs v hg (z := w) (half_pos (depth_pos hw))
    (by linarith only [depth_le_gap w])
  have hb := mul_le_mul_of_nonneg_left he (window_pos T p hw).le
  let N := gauge L T X S n v
  have hN : 0 ≤ N := Real.sqrt_nonneg _
  let E := Real.exp (-((n : ℝ)+1) * (depth w/2))
  calc
    _ ≤ window T p w * (E * (√2 * N * √(‖diskFactor T w‖ / depth w))) := hb
    _ = (window T p w * √(‖diskFactor T w‖ / depth w)) * E * (√2 * N) := by ring
    _ = (depth w)^p * E * (√2 * N) := by rw [window_mul_sqrt _ _ hw]
    _ ≤ ((2*p)^p * decay p n) * (√2 * N) :=
      mul_le_mul_of_nonneg_right (radial_decay hpos hw n) (by positivity)
    _ = _ := by unfold N; ring

theorem decay_product (ν : ℝ) (n : ℕ) :
    decay ν n * decay (ν-2) n = decay (2*(ν-1)) n := by
  unfold decay
  rw [← Real.rpow_add (by positivity)]
  congr 1
  ring

/-- Weighted comparison at the improved rate, assuming only the coarse gauge estimate. -/
theorem gap_bound (hx : DiskGeometry T d X) (hL : 0 < L)
    (hs : Profile L T d X H S) (hν : 4 < ν) {C : ℝ} (hC : 0 < C) :
    ∃ R : ℝ, 0 < R ∧ ∀ {n : ℕ} (v : Data n), v.Glued L →
      gauge L T X S n v ≤ C * decay ν n → ∀ w ∈ disk,
      window T (ν-2) w * ‖first X S v w - second L X S v w‖ ≤
        R * decay (2*(ν-1)) n := by
  obtain ⟨A, hA, ha⟩ := weighted_difference hx hL hs (show 1 < ν-2 by linarith)
  refine ⟨A*C, mul_pos hA hC, ?_⟩
  intro n v hg hb w hw
  refine (ha v hg w hw).trans ?_
  rw [← decay_product, ← mul_assoc, mul_assoc A C]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb hA.le)
    (by unfold decay; positivity)

theorem first_conj (hx : DiskGeometry T d X) (hs : Profile L T d X H S)
    (hr : ∀ z ∈ disk, X (conj z) = conj (X z)) (v : Data n) (hw : w ∈ disk) :
    first X S v (conj w) = conj (first X S v w) := by
  have ha := ball_subset_away T hw
  simp only [first, Pi.sub_apply, hs.symmetry _ ha, pull,
    (Strip.leftChart hx).deriv_conj hr _ ha, hr _ hw, map_sub, map_div₀]
  simp [Data.A]

end TetrationEnergy.Single.Rate

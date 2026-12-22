import TetrationEnergy.WeldingRate

/-! From normalized velocities to the inverse Abel coordinate on one interval. -/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Welding
open MeasureTheory Set

/-- Constants a,b bound a positive continuous velocity on the entire interval. -/
structure Speed (a b : ℝ) (v : ℝ → ℝ) : Prop where
  pos : 0 < a
  cont : ContinuousOn v (Icc 0 1)
  lower : ∀ t ∈ Icc (0:ℝ) 1, a ≤ v t
  upper : ∀ t ∈ Icc (0:ℝ) 1, v t ≤ b

def time (v : ℝ → ℝ) (x : ℝ) : ℝ := ∫ t in (0:ℝ)..x, (v t)⁻¹

variable {a b x y s ε : ℝ} {v w : ℝ → ℝ}

private theorem Speed.top (hv : Speed a b v) : 0 < b :=
  hv.pos.trans_le ((hv.lower 0 (left_mem_Icc.mpr zero_le_one)).trans
    (hv.upper 0 (left_mem_Icc.mpr zero_le_one)))

private theorem Speed.int (hv : Speed a b v) (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1)
    (h : x ≤ y) : IntervalIntegrable (fun t => (v t)⁻¹) volume x y := by
  have hc : ContinuousOn (fun t => (v t)⁻¹) (Icc 0 1) :=
    hv.cont.inv₀ (fun t ht => (hv.pos.trans_le (hv.lower t ht)).ne')
  exact (intervalIntegrable_iff_integrableOn_Icc_of_le h).2
    ((hc.mono (Icc_subset_Icc hx.1 hy.2)).integrableOn_Icc)

private theorem Speed.add (hv : Speed a b v) (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1)
    (h : x ≤ y) : time v x + (∫ t in x..y, (v t)⁻¹) = time v y :=
  intervalIntegral.integral_add_adjacent_intervals
    (hv.int (left_mem_Icc.mpr zero_le_one) hx hx.1) (hv.int hx hy h)

private theorem Speed.order (hv : Speed a b v) (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1)
    (h : x ≤ y) : y-x ≤ b * (time v y - time v x) := by
  have he : (∫ _ in x..y, b⁻¹) ≤ ∫ t in x..y, (v t)⁻¹ := by
    apply intervalIntegral.integral_mono_on h intervalIntegrable_const (hv.int hx hy h)
    intro t ht
    have hh := Icc_subset_Icc hx.1 hy.2 ht
    simpa only [one_div] using
      (one_div_le_one_div_of_le (hv.pos.trans_le (hv.lower t hh)) (hv.upper t hh))
  rw [intervalIntegral.integral_const, smul_eq_mul, ← div_eq_mul_inv] at he
  rw [mul_comm, ← div_le_iff₀ hv.top]
  linarith [hv.add hx hy h]

theorem Speed.inverse_dist (hv : Speed a b v) (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) :
    |x-y| ≤ b * |time v x - time v y| := by
  rcases le_total x y with h | h
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h), abs_sub_comm (time v x)]
    exact (hv.order hx hy h).trans (mul_le_mul_of_nonneg_left (le_abs_self _) hv.top.le)
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    exact (hv.order hy hx h).trans (mul_le_mul_of_nonneg_left (le_abs_self _) hv.top.le)

/-- s is the fractional height in [0,1], i.e. the actual height plus one. -/
theorem Speed.height_exists_unique (hv : Speed a b v) (hs : s ∈ Icc (0:ℝ) 1) :
    ∃! x, x ∈ Icc (0:ℝ) 1 ∧ time v x = s * time v 1 := by
  have h0 : (0:ℝ) ∈ Icc 0 1 := left_mem_Icc.mpr zero_le_one
  have h1 : (1:ℝ) ∈ Icc 0 1 := right_mem_Icc.mpr zero_le_one
  have hc : ContinuousOn (time v) (Icc 0 1) := by
    change ContinuousOn (fun y => ∫ t in (0:ℝ)..y, (v t)⁻¹) (Icc 0 1)
    simpa only [uIcc_of_le (zero_le_one : (0:ℝ) ≤ 1)] using
      (intervalIntegral.continuousOn_primitive_interval' (hv.int h0 h1 zero_le_one) left_mem_uIcc)
  have hz : time v 0 = 0 := by simp [time]
  have hp : 0 < time v 1 := by
    by_contra! hh
    have hl := hv.order h0 h1 zero_le_one
    rw [hz, sub_zero] at hl
    linarith [mul_nonpos_of_nonneg_of_nonpos hv.top.le hh]
  have hm : s * time v 1 ∈ Icc (time v 0) (time v 1) :=
    ⟨hz.le.trans (mul_nonneg hs.1 hp.le), mul_le_of_le_one_left hp.le hs.2⟩
  obtain ⟨x, hx, he⟩ := intermediate_value_Icc zero_le_one hc hm
  refine ⟨x, ⟨hx,he⟩, ?_⟩
  rintro y ⟨hy,he'⟩
  have hr := hv.inverse_dist hy hx
  rw [he,he',sub_self,abs_zero,mul_zero] at hr
  exact sub_eq_zero.mp (abs_nonpos_iff.mp hr)

private theorem travel_diff (hv : Speed a b v) (hw : Speed a b w)
    (hd : ∀ t ∈ Icc (0:ℝ) 1, |v t-w t| ≤ ε)
    (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) (h : x ≤ y) :
    |(∫ t in x..y, (v t)⁻¹) - (∫ t in x..y, (w t)⁻¹)| ≤ ε / a^2 * (y-x) := by
  rw [← intervalIntegral.integral_sub (hv.int hx hy h) (hw.int hx hy h), ← Real.norm_eq_abs,
    ← abs_of_nonneg (sub_nonneg.mpr h)]
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro t ht
  rw [uIoc_of_le h] at ht
  have hm : t ∈ Icc (0:ℝ) 1 := Icc_subset_Icc hx.1 hy.2 (Ioc_subset_Icc_self ht)
  have hp := hv.pos.trans_le (hv.lower t hm)
  have hq := hw.pos.trans_le (hw.lower t hm)
  have hprod : a^2 ≤ v t * w t := by
    rw [sq]
    exact mul_le_mul (hv.lower t hm) (hw.lower t hm) hv.pos.le hp.le
  simp only [Real.norm_eq_abs, inv_sub_inv hp.ne' hq.ne', abs_div,
    abs_of_pos (mul_pos hp hq), abs_sub_comm (w t)]
  exact div_le_div₀ ((abs_nonneg _).trans (hd t hm)) (hd t hm) (sq_pos_of_pos hv.pos) hprod

/-- Inverting the normalized time changes a uniform speed error ε by at most b/a². -/
theorem height_error (hv : Speed a b v) (hw : Speed a b w)
    (hd : ∀ t ∈ Icc (0:ℝ) 1, |v t-w t| ≤ ε)
    (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) (hs : s ∈ Icc (0:ℝ) 1)
    (ex : time v x = s * time v 1) (ey : time w y = s * time w 1) :
    |x-y| ≤ b * (ε / a^2) := by
  have h0 : (0:ℝ) ∈ Icc 0 1 := left_mem_Icc.mpr zero_le_one
  have h1 : (1:ℝ) ∈ Icc 0 1 := right_mem_Icc.mpr zero_le_one
  have hL := travel_diff hv hw hd h0 hy hy.1
  have hR := travel_diff hv hw hd hy h1 hy.2
  rw [sub_zero] at hL
  let d := ε / a^2
  have he : 0 ≤ d := div_nonneg ((abs_nonneg _).trans (hd 0 h0)) (sq_nonneg _)
  let L := time v y - time w y
  let R := (∫ t in y..1, (v t)⁻¹) - (∫ t in y..1, (w t)⁻¹)
  have hl : |L| ≤ d := hL.trans (mul_le_of_le_one_right he hy.2)
  have hr : |R| ≤ d := hR.trans (mul_le_of_le_one_right he (by linarith [hy.1]))
  have id : time v x - time v y = s*R - (1-s)*L := by
    unfold R L
    linear_combination ex - ey - s * (hv.add hy h1 hy.2) + s * (hw.add hy h1 hy.2)
  refine (hv.inverse_dist hx hy).trans (mul_le_mul_of_nonneg_left ?_ hv.top.le)
  rw [id]
  apply (abs_sub _ _).trans
  rw [abs_mul, abs_mul, abs_of_nonneg hs.1, abs_of_nonneg (sub_nonneg.mpr hs.2)]
  exact (add_le_add (mul_le_mul_of_nonneg_left hr hs.1)
      (mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr hs.2))).trans (le_of_eq (by change _ = d; ring))

end TetrationEnergy.Welding

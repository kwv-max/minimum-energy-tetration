import TetrationEnergy.Single.Geometry.MapsRadii

/-! Uniform estimates at the two ends and on the central lower edge.
Here the separation is 0.03, the same one used in §5. -/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Maps
open Set Real Fixed
open Complex (I)
open scoped ComplexConjugate
variable {L T d κ : ℝ} {z : ℂ}

private theorem tail_both_left (hc : Contour.BaseBounds L T d)
    (hκ : κ = Y L * d / sin T) (hz : z.re ≤ -5) :
    gauge (J₀ L z) ≤ κ - 0.03 ∧
    gauge (Complex.exp ((L:ℂ)*J₀ L z)) ≤ κ - 0.03 := by
  have p := hc.parameters.1
  obtain ⟨hg,hp,_⟩ := endpoint_estimates hc hκ
  have hd := Contour.coordinate_tail (by linarith [p.Y_range.1] : 0 < Y L) hz
  constructor
  · linarith only [gauge_translate hd,hg,p.Y_range.2]
  let w := (L:ℂ) * (J₀ L z - P L)
  have hw : ‖w‖ ≤ 0.03 := by
    unfold w
    rw [norm_mul, Complex.norm_real,Real.norm_of_nonneg p.root.Lpos.le]
    linarith only [mul_le_mul_of_nonneg_left hd p.root.Lpos.le, p.root.theta_eq, p.theta.2]
  have he : ‖Complex.exp w - 1‖ ≤ 0.031 := by
    have h := Complex.norm_exp_sub_one_sub_id_le (hw.trans (by norm_num))
    linarith only [hw,h,pow_le_pow_left₀ (norm_nonneg _) hw 2,
      norm_le_norm_sub_add (Complex.exp w - 1) w]
  have he' : Complex.exp ((L:ℂ)*J₀ L z) - P L = P L * (Complex.exp w - 1) := by
    rw [mul_sub, mul_one]
    congr 1
    calc
      _ = Complex.exp ((L:ℂ)*P L + w) := by unfold w; congr 1; ring
      _ = _ := by rw [Complex.exp_add, p.root.fixed]
  have hh : ‖Complex.exp ((L:ℂ)*J₀ L z) - P L‖ ≤ 0.09 := by
    rw [he', norm_mul]
    exact (mul_le_mul hp he (norm_nonneg _) (by norm_num)).trans (by norm_num)
  exact (gauge_translate hh).trans (by linarith only [hg])

theorem tail_both (hc : Contour.BaseBounds L T d)
    (hκ : κ = Y L * d / sin T) (hz : 5 ≤ |z.re|) :
    gauge (J₀ L z) ≤ κ - 0.03 ∧
    gauge (Complex.exp ((L:ℂ)*J₀ L z)) ≤ κ - 0.03 := by
  rcases le_abs.mp hz with h|h
  · have ht := tail_both_left (z := -conj z) hc hκ (by simpa using h)
    rw [J_reflect, gauge_conj, show (L:ℂ)*conj (J₀ L z) = conj ((L:ℂ)*J₀ L z) by simp,
      Complex.exp_conj,gauge_conj] at ht
    exact ht
  exact tail_both_left hc hκ (by linarith)

theorem lower_step (hc : Contour.BaseBounds L T d)
    (hκ : κ = Y L * d / sin T)
    (hs : |z.re| ≤ 5 → z.im ∈ Icc (-2.43) 0) :
    gauge (Complex.exp ((L:ℂ)*J₀ L z)) ≤ κ - 0.03 := by
  rcases le_total 5 |z.re| with ht|ht
  · exact (tail_both hc hκ ht).2
  obtain ⟨hp,_,hq⟩ := endpoint_estimates hc hκ
  have hm := hs ht
  apply central_step hc.parameters.1 hm _ (hp.trans (by linarith)) hq
  intro hn
  have he : Complex.exp z = Complex.exp (π*I) := by
    rw [Complex.exp_pi_mul_I]
    linear_combination hn
  have hπ : ((π:ℂ)*I).im = π := by simp
  have he' := Complex.exp_inj_of_neg_pi_lt_of_le_pi
    (by linarith [hm.1,pi_gt_three]) (by linarith [hm.2,pi_pos])
    (by linarith [pi_pos]) hπ.le he
  rw [← he'] at hπ
  linarith [hm.2,pi_pos]

end TetrationEnergy.Single.Maps

import TetrationEnergy.Single.Contour.ContourTiltParams
import TetrationEnergy.Single.Geometry.MapsExponential

/-!
# Uniform contour and endpoint bounds from a lower axis slope

The two pole inequalities only need the lower slope D. The first also
gives enough room for the distances from the fixed point to both ends
of the integration interval. A tangent bound for the square root handles
the remaining term in the lower-edge estimate.
-/

set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.RangeProof
open Set Real Fixed

variable {L T d r s D : ℝ}

private theorem span_bounds (hT : T ∈ Icc 1.294 1.715) :
    T ∈ Ioo 0.625 (π - 0.625) ∧ |cos T / sin T| ≤ 0.30 ∧ 0 < sin T := by
  have hw : |π/2 - T| ≤ 0.28 := by
    rw [abs_le]
    constructor <;> linarith only [hT.1, hT.2, Box.pi.lo, Box.pi.hi]
  have hc : |cos T| ≤ 0.28 := by
    rw [← sin_pi_div_two_sub]
    exact abs_sin_le_abs.trans hw
  have hs : 0.96 ≤ sin T := by
    rw [← cos_pi_div_two_sub]
    have h := pow_le_pow_left₀ (abs_nonneg _) hw 2
    rw [sq_abs] at h
    linarith only [h, one_sub_sq_div_two_le_cos (x := π/2 - T)]
  have hp : 0 < sin T := by linarith only [hs]
  refine ⟨⟨by linarith only [hT.1], by linarith only [hT.2, Box.pi.lo]⟩, ?_, hp⟩
  rw [abs_div, abs_of_pos hp, div_le_iff₀ hp]
  linarith only [hc, hs]

private theorem principal_mono {x y : ℝ} (ht : 0 < sin T) (hD : 0 < D) (hd : D ≤ d) :
    Contour.principalClearance T D x y ≤ Contour.principalClearance T d x y := by
  have hs : sin T ^ 2 ≤ 1 := by linarith only [sin_sq_add_cos_sq T, sq_nonneg (cos T)]
  have hh := pow_le_pow_left₀ hD.le hd 2
  have hq := le_div_self (sub_nonneg.mpr hh) (sq_pos_of_pos ht) hs
  rw [sub_div] at hq
  unfold Contour.principalClearance
  linarith only [hh, hq]

private theorem loss_bound (hD : 1 ≤ D) (hr : 0 ≤ r) (hr' : r ≤ 0.031) :
    Contour.poleLoss D 0.3 r ≤ 0.04 := by
  have hd := zero_lt_one.trans_le hD
  have hl : r / D ≤ 0.031 := (div_le_self hr hD).trans hr'
  unfold Contour.poleLoss
  linarith only [hr', pow_le_pow_left₀ hr hr' 2,
    pow_le_pow_left₀ (div_nonneg hr hd.le) hl 2]

private theorem signed (h : Certificate L) (hT : T ∈ Icc 1.294 1.715)
    (hD : 1 ≤ D) (hd : D ≤ d) (hr : 0 ≤ r) (hr' : r ≤ 0.031) (hs : 0 ≤ s)
    (hp : 0.084 + 0.04/D ≤ Contour.principalClearance T D (m L) (Y L))
    (ha : 8*s/D + 4*Contour.poleLoss D 0.3 r < Contour.principalClearance T D (m L) (Y L)) :
    ∃ μ, Contour.SignedData T d (m L) (Y L) D 0.3 r s μ := by
  obtain ⟨ht, hc, ht'⟩ := span_bounds hT
  have hD' := zero_lt_one.trans_le hD
  have hmono := principal_mono (x := m L) (y := Y L) ht' hD' hd
  have hclear : 0.02 ≤ Contour.clearance T d (m L) (Y L) := by
    change 0.02 ≤ Contour.principalClearance T d (m L) (Y L) - 8*0.005/d - 4*0.016
    rw [show (8:ℝ)*0.005 = 0.04 by norm_num]
    linarith only [hp, hmono, div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 0.04) hD' hd]
  have hμ : 0 < Contour.principalClearance T d (m L) (Y L) -
      8*s/d - 4*Contour.poleLoss D 0.3 r := by
    linarith only [ha, hmono, div_le_div_of_nonneg_left (by positivity : 0 ≤ 8*s) hD' hd]
  exact ⟨_, ⟨ht, hD.trans hd, hc, zero_lt_one.trans h.Y_range.1,
    ⟨h.m_range.1.le, h.m_range.2.le⟩, hclear⟩, hD, hd, hr, hs, by linarith only [hr'],
    by norm_num, (le_abs_self _).trans (hc.trans (by norm_num)), loss_bound hD hr hr', hμ, le_rfl⟩

private theorem slope_gap (hD : 1.18 ≤ D) :
    0.24 ≤ (D^2-1)/3 + (0.084 + 0.04/D) := by
  have hd : 0 < D := by linarith only [hD]
  rcases le_total D 1.5 with h | h
  · have hq := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 0.04) hd h
    linarith only [hq, pow_le_pow_left₀ (by norm_num) hD 2]
  · linarith only [pow_le_pow_left₀ (by norm_num) h 2, show 0 ≤ 0.04/D by positivity]

private theorem distance_bound {x y M : ℝ} (hD : 1.18 ≤ D) (ht : 0 < sin T)
    (hy : 1.32 ≤ y) (hM : M^2 ≤ 1)
    (hp : 0.084 + 0.04/D ≤ D^2/sin T^2 - 1 - M^2/y^2 - (D^2-1)/3)
    (hx : x^2 ≤ M^2 + y^2) : x ≤ y*D/sin T - 0.12 := by
  have hy' : 0 < y := by linarith only [hy]
  have hd : 0 < D := by linarith only [hD]
  have hq : 0.24 ≤ D^2/sin T^2 - 1 - M^2/y^2 := by linarith only [slope_gap hD, hp]
  have hk : M^2 + 1.24*y^2 ≤ (y*D/sin T)^2 := by
    have hq' := mul_le_mul_of_nonneg_right hq (sq_nonneg y)
    rw [sub_mul, sub_mul, div_mul_cancel₀ _ (pow_ne_zero 2 hy'.ne')] at hq'
    rw [div_pow, mul_pow, mul_div_assoc]
    linarith only [hq']
  have hxy : x ≤ 1.26*y := by
    apply le_of_sq_le_sq _ (by positivity)
    linarith only [hx, hM, pow_le_pow_left₀ (by norm_num) hy 2]
  rw [le_sub_iff_add_le]
  apply le_of_sq_le_sq _ (by positivity)
  linarith only [hx, hxy, hk, hy, mul_le_mul_of_nonneg_right hy hy'.le]

private theorem norm_point (L : ℝ) : ‖P L‖^2 = m L^2 + Y L^2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, P]
  simp [sq]

private theorem gauge_bound (h : Certificate L) (hD : 1.18 ≤ D) (ht : 0 < sin T)
    (hY : 1.32 ≤ Y L)
    (hp : 0.084 + 0.04/D ≤ D^2/sin T^2 - 1 -
      (max (m L) (1-m L))^2/Y L^2 - (D^2-1)/3) :
    Maps.gauge (P L) ≤ Y L*D/sin T - 0.12 := by
  have h₀ := h.m_range.1.le
  have h₁ := h.m_range.2.le
  have hM : (max (m L) (1-m L))^2 ≤ 1 := by
    simpa using pow_le_pow_left₀ (h₀.trans (le_max_left _ _))
      (max_le h₁ (by linarith only [h₀] : 1-m L ≤ 1)) 2
  refine max_le (distance_bound hD ht hY hM hp ?_) (distance_bound hD ht hY hM hp ?_)
  · rw [norm_point]
    exact add_le_add (pow_le_pow_left₀ h₀ (le_max_left _ _) 2) le_rfl
  · rw [Maps.sq_dist_one, norm_point]
    change m L^2 + Y L^2 + 1 - 2*m L ≤ _
    linarith only [pow_le_pow_left₀ (sub_nonneg.mpr h₁) (le_max_right (m L) (1-m L)) 2]

/-- Both the signed contour data and the two real endpoint estimates follow
    from the scalar pole margins and a single tangent bound at radius 1.4. -/
theorem clearance (h : Fixed.Certificate L) (hT : T ∈ Icc 1.294 1.715)
    (hD : 1.18 ≤ D) (hd : D ≤ d) (hr : 0 ≤ r) (hr' : r ≤ 0.031) (hs : 0 ≤ s)
    (hY : 1.32 ≤ Y L) (hm : m L ≤ 0.83)
    (hp : 0.084 + 0.04/D ≤ D^2/sin T^2 - 1 -
      (max (m L) (1-m L))^2/Y L^2 - (D^2-1)/3)
    (ha : 8*s/D + 4*(0.3*r + 8*r^2 + (r/D)^2) < D^2/sin T^2 - 1 -
      (max (m L) (1-m L))^2/Y L^2 - (D^2-1)/3)
    (hk : 1 + 1.25*((m L^2 + Y L^2 + 1.4^2)/(2*1.4)) ≤ (Y L*D/sin T - 0.03)^2) :
    ∃ C μ, Contour.SignedData T d (m L) (Y L) D C r s μ ∧
      (Maps.gauge (P L) ≤ Y L*d/sin T - 0.12 ∧ ‖P L‖ ≤ 1.78 ∧
        1 + 1.25*‖P L‖ ≤ (Y L*d/sin T - 0.03)^2) := by
  have ht := (span_bounds hT).2.2
  have hκ := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hd (zero_lt_one.trans h.Y_range.1).le) ht.le
  have hg := gauge_bound h hD ht hY hp
  obtain ⟨μ, hsigned⟩ := signed h hT (by linarith only [hD]) hd hr hr' hs hp ha
  refine ⟨0.3, μ, hsigned, hg.trans (sub_le_sub hκ le_rfl), ?_, ?_⟩
  · apply le_of_sq_le_sq _ (by norm_num)
    rw [norm_point]
    linarith only [pow_le_pow_left₀ h.m_range.1.le hm 2,
      pow_le_pow_left₀ (zero_lt_one.trans h.Y_range.1).le h.Y_range.2.le 2]
  · have htangent : ‖P L‖ ≤ (m L^2 + Y L^2 + 1.4^2)/(2*1.4) := by
      rw [← norm_point L, le_div_iff₀ (by norm_num)]
      linarith only [sq_nonneg (‖P L‖ - 1.4)]
    have hκ₀ : 0 ≤ Y L*D/sin T - 0.03 := by
      have hn := (le_max_left ‖P L‖ ‖P L-1‖).trans hg
      linarith only [norm_nonneg (P L), hn]
    exact le_trans (by linarith only [htangent, hk])
      (pow_le_pow_left₀ hκ₀ (sub_le_sub hκ le_rfl) 2)

end TetrationEnergy.Single.RangeProof

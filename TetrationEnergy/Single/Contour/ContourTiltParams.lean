import TetrationEnergy.Single.Contour.ContourTiltGap
import TetrationEnergy.Single.Fixed.FixedGeometry

/-!
# Certified constants in A16

The wider enclosures of T and the weaker slope bounds suffice.
A single lower bound on the principal part controls both the central
segment and the horizontal continuation at t = 5.
-/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Contour
open Set Real Fixed
variable {T d m Y D A a b μ B M S κ : ℝ}

private theorem angle (hT : T ∈ Icc 1.294 1.713) :
    T ∈ Ioo 0.625 (π - 0.625) ∧ |cos T / sin T| ≤ 0.30 := by
  have hw : |π/2-T| ≤ 0.28 := by
    rw [abs_le]
    constructor <;> linarith only [hT.1,hT.2,Box.pi.lo,Box.pi.hi]
  have hc : |cos T| ≤ 0.28 := by
    rw [← sin_pi_div_two_sub]
    exact abs_sin_le_abs.trans hw
  have hs : 0.96 ≤ sin T := by
    rw [← cos_pi_div_two_sub]
    have h := pow_le_pow_left₀ (abs_nonneg _) hw 2
    rw [sq_abs] at h
    linarith only [h,one_sub_sq_div_two_le_cos (x := π/2-T)]
  refine ⟨⟨by linarith only [hT.1], by linarith only [hT.2,Box.pi.lo]⟩,?_⟩
  have hp : 0 < sin T := by linarith only [hs]
  rw [abs_div,abs_of_pos hp,div_le_iff₀ hp]
  linarith only [hc,hs]

theorem sin_sq_two (hT : T ∈ Icc 1.294 1.319) : sin T^2 ≤ 0.939 := by
  have hl : 0.25175 ≤ π/2 - T := by linarith only [Box.pi.lo,hT.2]
  have hh : π/2 - T ≤ 0.28 := by linarith only [Box.pi.hi,hT.1]
  have hp : 0 ≤ π/2 - T := by linarith only [hl]
  have hc : 0.248 ≤ cos T := by
    rw [← sin_pi_div_two_sub]
    linarith only [hl,sin_ge_sub_cube hp,pow_le_pow_left₀ hp hh 3]
  linarith only [sin_sq_add_cos_sq T,pow_le_pow_left₀ (by norm_num) hc 2]

private theorem principal_lower (ha : T ∈ Ioo 0 π)
    (hs : sin T^2 ≤ S) (hS : S ≤ 1) (hD : 0 < D) (hd : D ≤ d)
    (hM : max m (1-m) ≤ M) (hB : 0 < B) (hY : B ≤ Y) :
    D^2/S - 1 - M^2/B^2 - (D^2-1)/3 ≤ principalClearance T d m Y := by
  have hp := sin_pos_of_pos_of_lt_pi ha.1 ha.2
  have hS' := (sq_pos_of_pos hp).trans_le hs
  have hm : 0 ≤ max m (1-m) := by
    linarith only [le_max_left m (1-m),le_max_right m (1-m)]
  have hq := div_le_div₀ (sq_nonneg M) (pow_le_pow_left₀ hm hM 2)
    (sq_pos_of_pos hB) (pow_le_pow_left₀ hB.le hY 2)
  have hq' := div_le_div_of_nonneg_left (sq_nonneg d) (sq_pos_of_pos hp) hs
  have hz : d^2 - D^2 ≤ d^2/S - D^2/S := by
    rw [← sub_div]
    exact le_div_self (sub_nonneg.mpr (pow_le_pow_left₀ hD.le hd 2)) hS' hS
  unfold principalClearance
  linarith only [hq,hq',hz,pow_le_pow_left₀ hD.le hd 2]

private theorem signed_of (ha : T ∈ Ioo 0.625 (π - 0.625)) (hc : |cos T / sin T| ≤ 0.30)
    (hs : sin T^2 ≤ S) (hS : S ≤ 1) (hD : 1 ≤ D) (hd : D ≤ d)
    (hm : m ∈ Icc 0 1) (hM : max m (1-m) ≤ M) (hB : 0 < B) (hY : B ≤ Y)
    (ha₀ : 0 ≤ a) (hb : 0 ≤ b) (ha' : 4*a*5 ≤ 0.625)
    (hA : 0 ≤ A) (hT : cos T / sin T ≤ A) (he : poleLoss D A a ≤ 0.04) (hμ : 0 < μ)
    (h₁ : 0.02 ≤ D^2/S - 1 - M^2/B^2 - (D^2-1)/3 - 8*0.005/D - 4*0.016)
    (h₂ : μ ≤ D^2/S - 1 - M^2/B^2 - (D^2-1)/3 - 8*b/D - 4*poleLoss D A a) :
    SignedData T d m Y D A a b μ := by
  have hD' := zero_lt_one.trans_le hD
  have hp := principal_lower (T := T) ⟨by linarith only [ha.1],by linarith only [ha.2]⟩
    hs hS hD' hd hM hB hY
  refine ⟨⟨ha,hD.trans hd,hc,hB.trans_le hY,hm,?_⟩,hD,hd,ha₀,hb,ha',hA,hT,he,hμ,?_⟩
  · exact h₁.trans (sub_le_sub (sub_le_sub hp
      (div_le_div_of_nonneg_left (by norm_num) hD' hd)) le_rfl)
  · exact h₂.trans (sub_le_sub (sub_le_sub hp
      (div_le_div_of_nonneg_left (by positivity) hD' hd)) le_rfl)

theorem signed_two (hT : T ∈ Icc 1.294 1.319) (hd : 1.208 ≤ d) :
    SignedData T d (Fixed.m (log 2)) (Fixed.Y (log 2)) 1.208 0.30 0.0145 (0.025/6) 0.071 := by
  obtain ⟨ha,hc⟩ := angle (T := T) ⟨hT.1,by linarith only [hT.2]⟩
  have hm : max (Fixed.m (log 2)) (1 - Fixed.m (log 2)) ≤ 0.825 :=
    max_le (by linarith only [two_m.hi]) (by linarith only [two_m.lo])
  refine signed_of (B := 1.567) ha hc (sin_sq_two hT) (by norm_num) (by norm_num) hd
    ⟨Fixed.two.m_range.1.le,Fixed.two.m_range.2.le⟩ hm (by norm_num)
    (by linarith only [two_Y.lo]) ?_ ?_ ?_ ?_ ((le_abs_self _).trans hc) ?_ ?_ ?_ ?_
  all_goals norm_num [poleLoss]

theorem signed_e (hT : T ∈ Icc 1.649 1.713) (hd : 1.280 ≤ d) :
    SignedData T d (Fixed.m 1) (Fixed.Y 1) 1.280 0 0.028 0.0095 0.0791 := by
  obtain ⟨ha,hc⟩ := angle (T := T) ⟨by linarith only [hT.1],hT.2⟩
  have hm : max (Fixed.m 1) (1 - Fixed.m 1) ≤ 0.6819 :=
    max_le (by linarith only [e_m.hi]) (by linarith only [e_m.lo])
  have hs : sin T^2 ≤ 1 := by linarith only [sin_sq_add_cos_sq T,sq_nonneg (cos T)]
  have ht : cos T / sin T ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (cos_nonpos_of_pi_div_two_le_of_le
      (by linarith only [Box.pi.hi,hT.1]) (by linarith only [pi_gt_three,hT.2]))
      (sin_pos_of_pos_of_lt_pi (by linarith only [hT.1]) (by linarith only [pi_gt_three,hT.2])).le
  refine signed_of (B := 1.3372) ha hc hs le_rfl (by norm_num) hd
    ⟨Fixed.e.m_range.1.le,Fixed.e.m_range.2.le⟩ hm (by norm_num)
    (by linarith only [e_Y.lo]) ?_ ?_ ?_ ?_ ht ?_ ?_ ?_ ?_
  all_goals norm_num [poleLoss]

theorem radius_two (hT : T ∈ Icc 1.294 1.319) (hd : 1.208 ≤ d)
    (hκ : κ = Fixed.Y (log 2)*d/sin T) : 1.948 < κ := by
  have h := (signed_two hT hd).pole
  have hs := sin_pos_of_pos_of_lt_pi h.angle'.1 h.angle'.2
  have hq : sin T ≤ 0.970 := le_of_sq_le_sq ((sin_sq_two hT).trans (by norm_num)) (by norm_num)
  rw [hκ,lt_div_iff₀ hs]
  linarith only [hq,mul_le_mul two_Y.lo hd (by norm_num) two_Y.positive.le]

theorem radius_e (hT : T ∈ Icc 1.649 1.713) (hd : 1.280 ≤ d)
    (hκ : κ = Fixed.Y 1*d/sin T) : 1.711 < κ := by
  have h := (signed_e hT hd).pole
  have hs := sin_pos_of_pos_of_lt_pi h.angle'.1 h.angle'.2
  rw [hκ,lt_div_iff₀ hs]
  linarith only [sin_le_one T,mul_le_mul e_Y.lo hd (by norm_num) e_Y.positive.le]

end TetrationEnergy.Single.Contour

import TetrationEnergy.Single.Contour.ContourGap
import TetrationEnergy.Single.Fixed.FixedNumerics

/-!
# Pole parameters for the two bases

Only the intervals for T and the lower bounds for d₀ in §3 are needed.
The bounds for m and Y come from the certified fixed point in Lean.
-/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Contour
open Set Real Fixed
variable {T d m Y : ℝ}

structure PoleParameters (T d m Y : ℝ) : Prop where
  angle : T ∈ Ioo 0.625 (π - 0.625)
  lower : 1 ≤ d
  cot : |cos T / sin T| ≤ 0.30
  Y_pos : 0 < Y
  m_range : m ∈ Icc 0 1
  clear : 0.02 ≤ clearance T d m Y

theorem PoleParameters.angle' (h : PoleParameters T d m Y) : T ∈ Ioo 0 π :=
  ⟨by linarith only [h.angle.1],by linarith only [h.angle.2]⟩

private theorem angle_bound (hT : T ∈ Icc 1.298 1.671) :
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

private theorem angle_two (hT : T ∈ Icc 1.298 1.306) : sin T^2 ≤ 0.935 := by
  have hl : 0.264 ≤ π/2 - T := by linarith only [Box.pi.lo,hT.2]
  have hh : π/2 - T ≤ 0.28 := by linarith only [Box.pi.hi,hT.1]
  have hp : 0 ≤ π/2 - T := by linarith only [hl]
  have hc : 0.26 ≤ cos T := by
    rw [← sin_pi_div_two_sub]
    linarith only [hl,sin_ge_sub_cube hp,pow_le_pow_left₀ hp hh 3]
  linarith only [sin_sq_add_cos_sq T,pow_le_pow_left₀ (by norm_num) hc 2]

private theorem clearance_bound {D S M B : ℝ} (ha : T ∈ Ioo 0 π)
    (hs : sin T^2 ≤ S) (hS : S ≤ 1) (hD : 0 < D) (hd : D ≤ d)
    (hM : max m (1-m) ≤ M) (hB : 0 < B) (hY : B ≤ Y) :
    D^2/S - 1 - M^2/B^2 - (D^2-1)/3 - 8*0.005/D - 4*0.016 ≤ clearance T d m Y := by
  have hp := sin_pos_of_pos_of_lt_pi ha.1 ha.2
  have hS' := (sq_pos_of_pos hp).trans_le hs
  have hm : 0 ≤ max m (1-m) := by
    linarith only [le_max_left m (1-m),le_max_right m (1-m)]
  have hq := div_le_div₀ (sq_nonneg M) (pow_le_pow_left₀ hm hM 2)
    (sq_pos_of_pos hB) (pow_le_pow_left₀ hB.le hY 2)
  have hq' := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 8*0.005) hD hd
  have hq'' := div_le_div_of_nonneg_left (sq_nonneg d) (sq_pos_of_pos hp) hs
  have hz : d^2 - D^2 ≤ d^2/S - D^2/S := by
    rw [← sub_div]
    exact le_div_self (sub_nonneg.mpr (pow_le_pow_left₀ hD.le hd 2)) hS' hS
  unfold clearance
  linarith only [hq,hq',hq'',hz,pow_le_pow_left₀ hD.le hd 2]

theorem parameters_two (hT : T ∈ Icc 1.298 1.306) (hd : 1.215 ≤ d) :
    PoleParameters T d (Fixed.m (log 2)) (Fixed.Y (log 2)) := by
  obtain ⟨ha,hc⟩ := angle_bound (T := T) ⟨hT.1,by linarith only [hT.2]⟩
  refine ⟨ha, by linarith only [hd],hc,two_Y.positive,
    ⟨two_m.positive.le,by linarith only [two_m.hi]⟩,?_⟩
  have hm : max (Fixed.m (log 2)) (1 - Fixed.m (log 2)) ≤ 0.825 :=
    max_le (by linarith only [two_m.hi]) (by linarith only [two_m.lo])
  apply le_trans _ (clearance_bound (B := 1.567)
    ⟨by linarith only [ha.1],by linarith only [ha.2]⟩ (angle_two hT) (by norm_num)
    (by norm_num) hd hm (by norm_num) (by linarith only [two_Y.lo]))
  norm_num

theorem parameters_e (hT : T ∈ Icc 1.662 1.671) (hd : 1.286 ≤ d) :
    PoleParameters T d (Fixed.m 1) (Fixed.Y 1) := by
  obtain ⟨ha,hc⟩ := angle_bound (T := T) ⟨by linarith only [hT.1],hT.2⟩
  refine ⟨ha,by linarith only [hd],hc,e_Y.positive,
    ⟨e_m.positive.le,by linarith only [e_m.hi]⟩,?_⟩
  have hm : max (Fixed.m 1) (1 - Fixed.m 1) ≤ 0.682 :=
    max_le (by linarith only [e_m.hi]) (by linarith only [e_m.lo])
  have hs : sin T^2 ≤ 1 := by linarith only [sin_sq_add_cos_sq T,sq_nonneg (cos T)]
  apply le_trans _ (clearance_bound (B := 1.337)
    ⟨by linarith only [ha.1],by linarith only [ha.2]⟩ hs le_rfl
    (by norm_num) hd hm (by norm_num) (by linarith only [e_Y.lo]))
  norm_num

end TetrationEnergy.Single.Contour

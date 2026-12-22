import TetrationEnergy.Single.Contour.ContourPoleChart

/-!
# A16 with the sign of the height correction

Write y for the height above iπ, x for the positive horizontal
displacement and D for a lower bound on d. A is an upper bound on the
positive part of cot T, so A = 0 is allowed for T ≥ π/2.
-/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Contour
open Set Real
variable {T t x y d D a b A : ℝ}

def poleLoss (D A a : ℝ) := A*a + 8*a^2 + (a/D)^2

private theorem principal (hd : 0 < d) (ht : 0 < t) (hb : 0 ≤ b) :
    1/(t/2)^2 - 8*b/d ≤ d^2/((d*t+b*t^3)/2)^2 := by
  field_simp
  linarith only [show 0 ≤ b^3*t^6 by positivity,show 0 ≤ d*b^2*t^4 by positivity]

private theorem comparison (hd : 1 ≤ d) (ht : 0 < t) (hb : 0 ≤ b) :
    -(d^2-1)/3 - 8*b/d ≤ d^2/sinh ((d*t+b*t^3)/2)^2 - 1/sinh (t/2)^2 := by
  have hp := half_pos ht
  have ht' : t/2 ≤ (d*t+b*t^3)/2 := by
    linarith only [mul_le_mul_of_nonneg_right hd ht.le,show 0 ≤ b*t^3 by positivity]
  have h := sinhError_mono hp (hp.trans_le ht') ht'
  have h₀ := mul_le_mul_of_nonneg_left (sinhError_lower hp)
    (show 0 ≤ d^2-1 by nlinarith)
  have hm := mul_le_mul_of_nonneg_left h (sq_nonneg d)
  unfold sinhError at hm h₀
  have hp' := principal (zero_lt_one.trans_le hd) ht hb
  simp only [div_eq_mul_inv] at hm h₀ hp' ⊢
  linarith only [hm,h₀,hp']

private theorem tilted_numerator (hA : 0 ≤ A) (hc : cos T / sin T ≤ A)
    (hy : 0 < y) (hy' : y ≤ 0.625) (hq : y ≤ a*t^2) (hl : y ≤ 4*a*t) :
    1-(A*a+8*a^2)*t^2 ≤ cos y - cos T / sin T * sin y := by
  have hs := sin_pos_of_pos_of_lt_pi hy (by linarith only [hy',pi_gt_three])
  have hp := mul_le_mul hc ((sin_le hy.le).trans hq) hs.le hA
  linarith only [hp,one_sub_sq_div_two_le_cos (x := y),pow_le_pow_left₀ hy.le hl 2]

private theorem width_lower (hD : 1 ≤ D) (hd : D ≤ d) (hb : 0 ≤ b) (ht : 0 < t) :
    d*t/2 ≤ sinh ((d*t+b*t^3)/2) := by
  have hd' := zero_lt_one.trans_le (hD.trans hd)
  have hh : d*t/2 ≤ (d*t+b*t^3)/2 := by
    linarith only [show 0 ≤ b*t^3 by positivity]
  exact hh.trans (self_le_sinh_iff.mpr (by positivity))

private theorem denominator (hD : 1 ≤ D) (hd : D ≤ d) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (ht : 0 < t) (hy : 0 < y) (hq : y ≤ a*t^2) :
    sin (y/2)^2 ≤ (a/D)^2*t^2*sinh ((d*t+b*t^3)/2)^2 := by
  have hD' := zero_lt_one.trans_le hD
  have hh : D*t/2 ≤ sinh ((d*t+b*t^3)/2) :=
    le_trans (by gcongr) (width_lower hD hd hb ht)
  have he : |sin (y/2)| ≤ a/D*t*sinh ((d*t+b*t^3)/2) := by
    apply abs_sin_le_abs.trans
    rw [abs_of_pos (half_pos hy)]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ a/D*t))
    field_simp
    linarith only [hq]
  have hp := pow_le_pow_left₀ (abs_nonneg _) he 2
  rwa [sq_abs,mul_pow,mul_pow] at hp

theorem signed_ratio (hD : 1 ≤ D) (hd : D ≤ d) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hA : 0 ≤ A) (hc : cos T / sin T ≤ A) (he : poleLoss D A a ≤ 0.04)
    (ht : t ∈ Ioc 0 5) (hx : x ∈ Ioc 0 (d*t+b*t^3))
    (hy : 0 < y) (hy' : y ≤ 0.625) (hq : y ≤ a*t^2) (hl : y ≤ 4*a*t) :
    (1 - poleLoss D A a*t^2)/sinh ((d*t+b*t^3)/2)^2 ≤ poleRatio T x y := by
  have hs := sinh_pos_iff.mpr (half_pos hx.1)
  have hs' : sinh (x/2) ≤ sinh ((d*t+b*t^3)/2) :=
    sinh_le_sinh.mpr (by linarith only [hx.2])
  have hp := hs.trans_le hs'
  have hn : 0 ≤ 1 - poleLoss D A a*t^2 := by
    linarith only [mul_le_mul_of_nonneg_right he (sq_nonneg t),pow_le_pow_left₀ ht.1.le ht.2 2]
  have hj : 0 ≤ poleLoss D A a := by unfold poleLoss; positivity
  rw [poleRatio,div_le_div_iff₀ (by positivity) (by positivity)]
  have hh := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs.le hs' 2) hn
  have hh' := mul_nonneg hj (sq_nonneg (t*sin (y/2)))
  unfold poleLoss at hh hh' ⊢
  linarith only [mul_le_mul_of_nonneg_right (tilted_numerator hA hc hy hy' hq hl)
    (sq_nonneg (sinh ((d*t+b*t^3)/2))),hh,hh',denominator hD hd ha hb ht.1 hy hq]

theorem signed_gap (hD : 1 ≤ D) (hd : D ≤ d) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hA : 0 ≤ A) (hc : cos T / sin T ≤ A) (he : poleLoss D A a ≤ 0.04)
    (ht : t ∈ Ioc 0 5) (hx : x ∈ Ioc 0 (d*t+b*t^3))
    (hy : 0 < y) (hy' : y ≤ 0.625) (hq : y ≤ a*t^2) (hl : y ≤ 4*a*t) :
    -(d^2-1)/3 - 8*b/d - 4*poleLoss D A a ≤ d^2*poleRatio T x y - 1/sinh (t/2)^2 := by
  have hd' := zero_lt_one.trans_le (hD.trans hd)
  have hh := width_lower hD hd hb ht.1
  have ht' := ht.1
  have hp : 0 < sinh ((d*t+b*t^3)/2) := lt_of_lt_of_le (by positivity) hh
  have hq' : (d^2*t^2)/sinh ((d*t+b*t^3)/2)^2 ≤ 4 := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [pow_le_pow_left₀ (by positivity) hh 2]
  have hq'' := mul_le_mul_of_nonneg_left hq' (show 0 ≤ poleLoss D A a by
    unfold poleLoss; positivity)
  have h₁ := comparison (hD.trans hd) ht.1 hb
  have h₂ := mul_le_mul_of_nonneg_left (signed_ratio hD hd ha hb hA hc he ht hx hy hy' hq hl)
    (sq_nonneg d)
  simp only [div_eq_mul_inv] at hq'' h₁ h₂ ⊢
  linarith only [hq'',h₁,h₂]

variable {m Y μ κ : ℝ} {U : ℂ → ℂ}

def principalClearance (T d m Y : ℝ) :=
  d^2/sin T^2 - 1 - (max m (1-m))^2/Y^2 - (d^2-1)/3

structure SignedData (T d m Y D A a b μ : ℝ) : Prop where
  pole : PoleParameters T d m Y
  lower : 1 ≤ D
  slope : D ≤ d
  pos_a : 0 ≤ a
  pos_b : 0 ≤ b
  narrow : 4*a*5 ≤ 0.625
  nonneg : 0 ≤ A
  cot_upper : cos T / sin T ≤ A
  small : poleLoss D A a ≤ 0.04
  pos : 0 < μ
  margin : μ ≤ principalClearance T d m Y - 8*b/d - 4*poleLoss D A a

/-- The required uniform margin at the pole. -/
theorem SignedData.gap (s : SignedData T d m Y D A a b μ)
    (ht : t ∈ Ioc 0 5) (hx : x ∈ Ioc 0 (d*t+b*t^3))
    (hy : 0 < y) (hq : y ≤ a*t^2) (hl : y ≤ 4*a*t) :
    μ ≤ d^2 * (1/sin T^2 + poleRatio T x y) -
      ((max m (1-m))^2/Y^2 + (cosh (t/2)/sinh (t/2))^2) := by
  have hs := sinh_pos_iff.mpr (half_pos ht.1)
  have he : (cosh (t/2)/sinh (t/2))^2 = 1+1/sinh (t/2)^2 := by
    rw [div_pow]
    field_simp
    linarith only [cosh_sq_sub_sinh_sq (t/2)]
  have hy' := hl.trans ((mul_le_mul_of_nonneg_left ht.2
    (mul_nonneg (by norm_num) s.pos_a)).trans s.narrow)
  have hg := signed_gap s.lower s.slope s.pos_a s.pos_b s.nonneg s.cot_upper s.small
    ht hx hy hy' hq hl
  have hm := s.margin
  rw [he]
  unfold principalClearance at hm
  simp only [div_eq_mul_inv] at hg hm ⊢
  linarith only [hg,hm]

theorem SignedData.pole_margin (s : SignedData T d m Y D A a b μ) (hκ : κ = Y*d/sin T)
    (ht : t ∈ Ioc 0 5) (hx : x ∈ Ioc 0 (d*t+b*t^3))
    (hy : 0 < y) (hq : y ≤ a*t^2) (hl : y ≤ 4*a*t)
    (hz : U (poleZ T x y) = poleZ T x y * poleValue m Y t) :
    farthest U (poleZ T x y) ^ 2 + μ*Y^2*‖poleZ T x y‖^2 ≤ κ^2 := by
  have hy' := hl.trans ((mul_le_mul_of_nonneg_left ht.2
    (mul_nonneg (by norm_num) s.pos_a)).trans s.narrow)
  have h₁ := poleZ_scale s.pole hx.1 (by rwa [abs_of_pos hy]) hκ
  have h₂ := farthest_pole s.pole hz
  have h₃ := s.gap ht hx hy hq hl
  linarith only [h₁,h₂,mul_le_mul_of_nonneg_left h₃ (show 0 ≤ Y^2*‖poleZ T x y‖^2 by positivity)]

end TetrationEnergy.Single.Contour

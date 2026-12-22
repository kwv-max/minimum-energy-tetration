import TetrationEnergy.DefectIntegral

/-! 양쪽 모서리에서 0으로 가는 원통 좌표를 써서 적분핵의 이차 상한을 얻는다. -/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Sector
open Set

/-- w와 1/w 사이의 좌표변환에서 두 분수의 차가 야코비안과 정확히 상쇄된다. -/
theorem reciprocal_change {w a b : ℂ} (hw : w ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0)
    (hwa : w-a ≠ 0) (hwb : w-b ≠ 0) :
    -w⁻¹ * ((w⁻¹-a⁻¹)⁻¹ - (w⁻¹-b⁻¹)⁻¹) = w * ((w-a)⁻¹ - (w-b)⁻¹) := by
  have h (x : ℂ) (hx : x ≠ 0) (he : w-x ≠ 0) :
      (w⁻¹-x⁻¹)⁻¹ = -(w*x)/(w-x) := by
    rw [show w⁻¹-x⁻¹ = (x-w)/(w*x) by field_simp, inv_div, ← neg_sub w x, div_neg, neg_div]
  rw [h a ha hwa, h b hb hwb]
  field_simp
  ring

/-- v는 0으로 가는 원통 좌표, u와 h는 두 아벨 도함수, factor는 경로 및 정규화 인자.
모든 상한을 같은 상수 C로 잡는다. -/
structure Cylinder where
  v : ℝ → ℂ
  u : ℝ → ℂ
  h : ℝ → ℂ
  factor : ℝ → ℂ
  a : ℂ
  b : ℂ
  C : ℝ
  pos : 0 ≤ C
  coord : ∀ t ∈ Icc (0:ℝ) 1, ‖v t‖ ≤ C*t^4
  left : ∀ t ∈ Icc (0:ℝ) 1, t*‖u t‖ ≤ C
  right : ∀ t ∈ Icc (0:ℝ) 1, t*‖h t‖ ≤ C
  scale : ∀ t ∈ Icc (0:ℝ) 1, ‖factor t‖ ≤ C
  sepA : ∀ t ∈ Icc (0:ℝ) 1, ‖(v t - a)⁻¹‖ ≤ C
  sepB : ∀ t ∈ Icc (0:ℝ) 1, ‖(v t - b)⁻¹‖ ≤ C

def Cylinder.kernel (D : Cylinder) (t : ℝ) :=
  D.factor t * D.v t * D.u t * D.h t * ((D.v t - D.a)⁻¹ - (D.v t - D.b)⁻¹)

theorem Cylinder.estimate (D : Cylinder) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    ‖D.kernel t‖ ≤ 2*D.C^5*t^2 := by
  have hn := D.pos
  have ht0 := ht.1
  rcases ht0.eq_or_lt with he | hp
  · subst t
    have hv : D.v 0 = 0 := norm_le_zero_iff.mp (by simpa using D.coord _ ht)
    simp [kernel,hv]
  have hs := (norm_sub_le _ _).trans (add_le_add (D.sepA t ht) (D.sepB t ht))
  unfold kernel
  simp only [norm_mul]
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hp)
  calc
    _ = ‖D.factor t‖ * ‖D.v t‖ * (t*‖D.u t‖) * (t*‖D.h t‖) *
        ‖(D.v t - D.a)⁻¹ - (D.v t - D.b)⁻¹‖ := by ring
    _ ≤ D.C * (D.C*t^4) * D.C * D.C * (D.C + D.C) := by
      exact mul_le_mul (mul_le_mul (mul_le_mul
        (mul_le_mul (D.scale t ht) (D.coord t ht) (by positivity) hn)
        (D.left t ht) (by positivity) (by positivity))
        (D.right t ht) (by positivity) (by positivity)) hs (by positivity) (by positivity)
    _ = _ := by ring

/-- 두 경계에서의 아벨 방정식이 곱의 차를 접합 오차로 바꾼다. -/
theorem paired_jump {p : ℂ → ℂ} {u : ℂ → ℂ} {L : ℝ} {z : ℂ}
    (hu : u (expMap L z) * (L * expMap L z) = u z) :
    u (expMap L z) * p (expMap L z) - u z * p z =
      u (expMap L z) * (p (expMap L z) - L * expMap L z * p z) := by
  rw [mul_sub, ← mul_assoc (u (expMap L z)) ((L:ℂ)*expMap L z), hu]

end TetrationEnergy.Sector

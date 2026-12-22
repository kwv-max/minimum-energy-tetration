/-
  TetrationEnergy/Geometry.lean
  크네저 기본 영역 H = { Re z ≥ m, |z| ≤ |P| }가
  실수축 점 m 중심의 원판 D_m = { |z - m| ≤ Y }에 완전히 포함된다는 기하 정리와
  밑 2, e, 3의 유리수 여유 조건 검증.
-/
import TetrationEnergy.Algebra

namespace TetrationEnergy

open OrderedField

/-- 순서체에서의 원판 평행이동 항등식: (x - m)^2 + y^2 = (x^2 + y^2) - 2mx + m^2. -/
theorem disk_shift_identity {R : Type} [OrderedField R] (m x y : R) :
    add (sq (sub x m)) (sq y) =
    add (sub (add (sq x) (sq y)) (mul two (mul m x))) (sq m) := by
  unfold sq sub two
  rw [left_distrib (add x (neg m)) x (neg m), right_distrib x (neg m) x, right_distrib x (neg m) (neg m)]
  rw [right_distrib one one (mul m x), one_mul]
  rw [mul_neg, neg_mul, neg_mul_neg, mul_comm x m]
  have hneg : neg (add (mul m x) (mul m x)) = add (neg (mul m x)) (neg (mul m x)) := by
    apply neg_eq_of_add_eq_zero
    rw [add_add_add_comm, add_right_neg, add_zero]
  rw [hneg]
  -- LHS: ((x*x + -mx) + (-mx + m*m)) + y*y
  -- RHS: ((x*x + y*y) + (-mx + -mx)) + m*m
  rw [add_add_add_comm (mul x x) (neg (mul m x)) (neg (mul m x)) (mul m m)]
  -- LHS: ((x*x + -mx) + (-mx + m*m)) -> wait: use add_assoc directly
  rw [add_assoc (add (mul x x) (neg (mul m x))) (add (neg (mul m x)) (mul m m)) (mul y y)]
  rw [add_comm (add (neg (mul m x)) (mul m m)) (mul y y)]
  rw [← add_assoc (add (mul x x) (neg (mul m x))) (mul y y) (add (neg (mul m x)) (mul m m))]
  rw [add_assoc (mul x x) (neg (mul m x)) (mul y y), add_comm (neg (mul m x)) (mul y y)]
  rw [← add_assoc (mul x x) (mul y y) (neg (mul m x))]
  rw [add_assoc (add (mul x x) (mul y y)) (neg (mul m x)) (add (neg (mul m x)) (mul m m))]
  rw [← add_assoc (neg (mul m x)) (neg (mul m x)) (mul m m)]
  rw [← add_assoc (add (mul x x) (mul y y)) (add (neg (mul m x)) (neg (mul m x))) (mul m m)]

/-- 핵심 기하 정리 (순서체 버전):
    m ≥ 0, x ≥ m, x^2 + y^2 ≤ m^2 + Y^2 이면 (x - m)^2 + y^2 ≤ Y^2.
    즉 크네저 기본 영역 H가 실수점 m 중심 원판 D_m에 완전히 포함된다. -/
theorem fundamental_region_in_disk {R : Type} [OrderedField R]
    {m Y x y : R}
    (hm : le zero m)
    (hxm : le m x)
    (hH : le (add (sq x) (sq y)) (add (sq m) (sq Y))) :
    le (add (sq (sub x m)) (sq y)) (sq Y) := by
  rw [disk_shift_identity m x y]
  have hmx : le (sq m) (mul m x) := by
    unfold sq
    exact mul_le_mul_of_nonneg_left hxm hm
  have h2mx : le (mul two (sq m)) (mul two (mul m x)) :=
    mul_le_mul_of_nonneg_left hmx (le_of_lt two_pos)
  have hneg : le (neg (mul two (mul m x))) (neg (mul two (sq m))) := by
    apply le_of_sub_nonneg
    unfold sub
    rw [neg_neg, add_comm]
    exact sub_nonneg_of_le h2mx
  have hsum : le (sub (add (sq x) (sq y)) (mul two (mul m x)))
                 (sub (add (sq m) (sq Y)) (mul two (sq m))) := by
    unfold sub
    exact add_le_add hH hneg
  have hsum2 := add_le_add_right hsum (sq m)
  have hrhs : add (sub (add (sq m) (sq Y)) (mul two (sq m))) (sq m) = sq Y := by
    unfold sub two
    rw [right_distrib one one (sq m), one_mul]
    have hnegM : neg (add (sq m) (sq m)) = add (neg (sq m)) (neg (sq m)) := by
      apply neg_eq_of_add_eq_zero
      rw [add_add_add_comm, add_right_neg, add_zero]
    rw [hnegM]
    rw [add_comm (sq m) (sq Y), add_assoc (sq Y) (sq m) (add (neg (sq m)) (neg (sq m)))]
    rw [← add_assoc (sq m) (neg (sq m)) (neg (sq m)), add_right_neg, zero_add]
    rw [add_assoc (sq Y) (neg (sq m)) (sq m), add_left_neg, add_zero]
  rw [hrhs] at hsum2
  exact hsum2

/-- 정수 버전 원판 포함 정리 (미르 Lean 4 검증 명제 직접 대응). -/
theorem int_fundamental_region_in_disk (m Y x y : Int)
    (hm : 0 ≤ m) (hxm : m ≤ x) (hH : x * x + y * y ≤ m * m + Y * Y) :
    (x - m) * (x - m) + y * y ≤ Y * Y := by
  have hmx : m * m ≤ m * x := Int.mul_le_mul_of_nonneg_left hxm hm
  grind

/-- 일반 실수 중심 s ≥ 0 (계수 좌표 s = 1 포함) 버전 원판 포함 정리. -/
theorem int_fundamental_region_in_shifted_disk (m Y x y s : Int)
    (hs : 0 ≤ s) (hxm : m ≤ x) (hH : x * x + y * y ≤ m * m + Y * Y) :
    (x - s) * (x - s) + y * y ≤ (m - s) * (m - s) + Y * Y := by
  have hsx : s * m ≤ s * x := Int.mul_le_mul_of_nonneg_left hxm hs
  grind

/-! ### 밑 2, e, 3의 끝점 수축 여유 검증 (정수 스케일 10^4 유리수 구간) -/

/-- 밑 2: m ∈ [8246/10000, 8247/10000], Y ≥ 15674/10000, δ = 1/10, a^(2δ)-1 ≤ 15/100.
    양 끝점 0과 1의 수축 반경이 모두 Y보다 엄격히 작다. -/
theorem base2_disk_margins :
    (8247 + 2000 < 15674) ∧ ((10000 - 8246) + 1500 < 15674) := by
  decide

/-- 밑 e: m ∈ [3181/10000, 3182/10000], Y ≥ 13372/10000, δ = 1/10, e^(2δ)-1 ≤ 2215/10000. -/
theorem baseE_disk_margins :
    (3182 + 2000 < 13372) ∧ ((10000 - 3181) + 2215 < 13372) := by
  decide

/-- 밑 3: m ∈ [2297/10000, 2298/10000], Y ≥ 12664/10000, δ = 1/10, 3^(2δ)-1 ≤ 2458/10000. -/
theorem base3_disk_margins :
    (2298 + 2000 < 12664) ∧ ((10000 - 2297) + 2458 < 12664) := by
  decide

end TetrationEnergy

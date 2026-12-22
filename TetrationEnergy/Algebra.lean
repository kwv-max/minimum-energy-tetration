/-
  TetrationEnergy/Algebra.lean
  최소 에너지 유일성과 소볼레프 부등식에 쓰이는 순수 대수·볼록성 보조정리.
  외부 라이브러리(Mathlib) 및 사용자 공리 없이 Lean 4.32.0 표준 커널만으로 검증한다.
-/

namespace TetrationEnergy

/-- 순수 실수 모델의 대수적 추상화를 위한 선형 순서체 인터페이스. -/
class OrderedField (R : Type) where
  zero : R
  one : R
  add : R → R → R
  neg : R → R
  mul : R → R → R
  inv : R → R
  le : R → R → Prop
  lt : R → R → Prop
  add_comm : ∀ a b, add a b = add b a
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_left_neg : ∀ a, add (neg a) a = zero
  mul_comm : ∀ a b, mul a b = mul b a
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  le_refl : ∀ a, le a a
  le_trans : ∀ {a b c}, le a b → le b c → le a c
  le_antisymm : ∀ {a b}, le a b → le b a → a = b
  le_total : ∀ a b, le a b ∨ le b a
  lt_iff_le_not_le : ∀ a b, lt a b ↔ le a b ∧ ¬ le b a
  add_le_add_left : ∀ {a b}, le a b → ∀ c, le (add c a) (add c b)
  mul_nonneg : ∀ {a b}, le zero a → le zero b → le zero (mul a b)
  mul_pos : ∀ {a b}, lt zero a → lt zero b → lt zero (mul a b)
  zero_lt_one : lt zero one
  mul_inv_cancel : ∀ {a}, a ≠ zero → mul a (inv a) = one

namespace OrderedField

variable {R : Type} [OrderedField R]

def sub (a b : R) : R := add a (neg b)
def sq (a : R) : R := mul a a
def two : R := add one one
def ofNat : Nat → R
  | 0 => zero
  | n + 1 => add (ofNat n) one

theorem add_zero (a : R) : add a zero = a := by
  rw [add_comm, zero_add]

theorem mul_one (a : R) : mul a one = a := by
  rw [mul_comm, one_mul]

theorem right_distrib (a b c : R) : mul (add a b) c = add (mul a c) (mul b c) := by
  rw [mul_comm, left_distrib, mul_comm c a, mul_comm c b]

theorem add_right_neg (a : R) : add a (neg a) = zero := by
  rw [add_comm, add_left_neg]

theorem add_left_cancel {a b c : R} (h : add a b = add a c) : b = c := by
  have h1 := congrArg (add (neg a)) h
  rw [← add_assoc, ← add_assoc, add_left_neg, zero_add, zero_add] at h1
  exact h1

theorem mul_zero (a : R) : mul a zero = zero := by
  have h : add (mul a zero) (mul a zero) = add (mul a zero) zero := by
    rw [← left_distrib, zero_add, add_zero]
  exact add_left_cancel h

theorem zero_mul (a : R) : mul zero a = zero := by
  rw [mul_comm, mul_zero]

theorem neg_eq_of_add_eq_zero {a b : R} (h : add a b = zero) : neg a = b := by
  have h1 : add a (neg a) = add a b := by rw [add_right_neg, h]
  exact add_left_cancel h1

theorem mul_neg (a b : R) : mul a (neg b) = neg (mul a b) := by
  symm
  apply neg_eq_of_add_eq_zero
  rw [← left_distrib, add_right_neg, mul_zero]

theorem neg_mul (a b : R) : mul (neg a) b = neg (mul a b) := by
  rw [mul_comm, mul_neg, mul_comm]

theorem neg_neg (a : R) : neg (neg a) = a :=
  neg_eq_of_add_eq_zero (add_left_neg a)

theorem neg_mul_neg (a b : R) : mul (neg a) (neg b) = mul a b := by
  rw [neg_mul, mul_neg, neg_neg]

theorem add_le_add_right {a b : R} (h : le a b) (c : R) : le (add a c) (add b c) := by
  rw [add_comm a c, add_comm b c]
  exact add_le_add_left h c

theorem add_le_add {a b c d : R} (h1 : le a b) (h2 : le c d) : le (add a c) (add b d) :=
  le_trans (add_le_add_right h1 c) (add_le_add_left h2 b)

theorem le_of_lt {a b : R} (h : lt a b) : le a b :=
  (lt_iff_le_not_le a b).mp h |>.1

theorem ne_of_lt {a b : R} (h : lt a b) : a ≠ b := by
  intro heq
  have hnot := (lt_iff_le_not_le a b).mp h |>.2
  rw [heq] at hnot
  exact hnot (le_refl b)

theorem lt_of_le_of_lt {a b c : R} (h1 : le a b) (h2 : lt b c) : lt a c := by
  rw [lt_iff_le_not_le] at h2 ⊢
  refine ⟨le_trans h1 h2.1, ?_⟩
  intro hca
  exact h2.2 (le_trans hca h1)

theorem lt_of_lt_of_le {a b c : R} (h1 : lt a b) (h2 : le b c) : lt a c := by
  rw [lt_iff_le_not_le] at h1 ⊢
  refine ⟨le_trans h1.1 h2, ?_⟩
  intro hca
  exact h1.2 (le_trans h2 hca)

theorem add_lt_add_left {a b : R} (h : lt a b) (c : R) : lt (add c a) (add c b) := by
  rw [lt_iff_le_not_le] at h ⊢
  refine ⟨add_le_add_left h.1 c, ?_⟩
  intro hcb
  have hba : le b a := by
    have h2 := add_le_add_left hcb (neg c)
    rw [← add_assoc, ← add_assoc, add_left_neg, zero_add, zero_add] at h2
    exact h2
  exact h.2 hba

theorem add_lt_add_right {a b : R} (h : lt a b) (c : R) : lt (add a c) (add b c) := by
  rw [add_comm a c, add_comm b c]
  exact add_lt_add_left h c

theorem sub_nonneg_of_le {a b : R} (h : le b a) : le zero (sub a b) := by
  have h1 := add_le_add_right h (neg b)
  rw [add_right_neg] at h1
  exact h1

theorem le_of_sub_nonneg {a b : R} (h : le zero (sub a b)) : le b a := by
  have h1 := add_le_add_right h b
  rw [zero_add] at h1
  unfold sub at h1
  rw [add_assoc, add_left_neg, add_zero] at h1
  exact h1

theorem sq_nonneg (a : R) : le zero (sq a) := by
  rcases le_total zero a with h | h
  · exact mul_nonneg h h
  · have hna : le zero (neg a) := by
      have h1 := add_le_add_right h (neg a)
      rw [zero_add, add_right_neg] at h1
      exact h1
    have hsq : le zero (mul (neg a) (neg a)) := mul_nonneg hna hna
    rw [neg_mul_neg] at hsq
    exact hsq

theorem sq_pos_of_ne_zero {a : R} (ha : a ≠ zero) : lt zero (sq a) := by
  rcases le_total zero a with h | h
  · have hlt : lt zero a := by
      rw [lt_iff_le_not_le]
      exact ⟨h, fun h2 => ha (le_antisymm h2 h)⟩
    exact mul_pos hlt hlt
  · have hna : lt zero (neg a) := by
      rw [lt_iff_le_not_le]
      refine ⟨?_, ?_⟩
      · have h1 := add_le_add_right h (neg a)
        rw [zero_add, add_right_neg] at h1
        exact h1
      · intro h2
        have h3 := add_le_add_right h2 a
        rw [add_left_neg, zero_add] at h3
        exact ha (le_antisymm h h3)
    have hsq := mul_pos hna hna
    rw [neg_mul_neg] at hsq
    exact hsq

/-- 4항 덧셈 교환 보조정리: (a + b) + (c + d) = (a + c) + (b + d). -/
theorem add_add_add_comm (a b c d : R) :
    add (add a b) (add c d) = add (add a c) (add b d) := by
  rw [add_assoc a b (add c d), ← add_assoc b c d, add_comm b c]
  rw [add_assoc c b d, ← add_assoc a c (add b d)]

/-- 4항 곱셈 교환 보조정리: (a * b) * (c * d) = (a * c) * (b * d). -/
theorem mul_mul_mul_comm (a b c d : R) :
    mul (mul a b) (mul c d) = mul (mul a c) (mul b d) := by
  rw [mul_assoc a b (mul c d), ← mul_assoc b c d, mul_comm b c]
  rw [mul_assoc c b d, ← mul_assoc a c (mul b d)]

/-- 일반 순서체에서의 평행사변형 항등식: (u + v)^2 + (u - v)^2 = 2 (u^2 + v^2). -/
theorem parallelogram (u v : R) :
    add (sq (add u v)) (sq (sub u v)) = mul two (add (sq u) (sq v)) := by
  unfold sq sub two
  rw [left_distrib (add u v) u v, right_distrib u v u, right_distrib u v v]
  rw [left_distrib (add u (neg v)) u (neg v), right_distrib u (neg v) u, right_distrib u (neg v) (neg v)]
  rw [right_distrib one one (add (mul u u) (mul v v)), one_mul]
  rw [mul_neg, neg_mul, neg_mul_neg, mul_comm v u]
  rw [add_add_add_comm (add (mul u u) (mul u v)) (add (mul u v) (mul v v))
                       (add (mul u u) (neg (mul u v))) (add (neg (mul u v)) (mul v v))]
  have h1 : add (add (mul u u) (mul u v)) (add (mul u u) (neg (mul u v)))
          = add (mul u u) (mul u u) := by
    rw [add_add_add_comm, add_right_neg, add_zero]
  have h2 : add (add (mul u v) (mul v v)) (add (neg (mul u v)) (mul v v))
          = add (mul v v) (mul v v) := by
    rw [add_add_add_comm, add_right_neg, zero_add]
  rw [h1, h2, add_add_add_comm]

/-- (u + v)^2 ≤ 2(u^2 + v^2) (일반 순서체 버전). -/
theorem sq_add_le_two_mul_add_sq (u v : R) :
    le (sq (add u v)) (mul two (add (sq u) (sq v))) := by
  rw [← parallelogram u v]
  have h := add_le_add_left (sq_nonneg (sub u v)) (sq (add u v))
  rw [add_zero] at h
  exact h

/-- u ≠ v이면 (u + v)^2 < 2(u^2 + v^2) (엄격 중점 볼록성). -/
theorem sq_add_lt_two_mul_add_sq {u v : R} (hne : u ≠ v) :
    lt (sq (add u v)) (mul two (add (sq u) (sq v))) := by
  rw [← parallelogram u v]
  have hsub : sub u v ≠ zero := by
    intro h0
    have h1 := congrArg (fun t => add t v) h0
    dsimp [sub] at h1
    rw [add_assoc, add_left_neg, add_zero, zero_add] at h1
    exact hne h1
  have hpos := sq_pos_of_ne_zero hsub
  have h := add_lt_add_left hpos (sq (add u v))
  rw [add_zero] at h
  exact h

/-- 자연수 곱셈 단조성: 0 ≤ a, b ≤ c 이면 a*b ≤ a*c. -/
theorem mul_le_mul_of_nonneg_left {a b c : R} (hbc : le b c) (ha : le zero a) :
    le (mul a b) (mul a c) := by
  apply le_of_sub_nonneg
  have hsub : le zero (sub c b) := sub_nonneg_of_le hbc
  have hmul : le zero (mul a (sub c b)) := mul_nonneg ha hsub
  have heq : mul a (sub c b) = sub (mul a c) (mul a b) := by
    unfold sub
    rw [left_distrib, mul_neg]
  rw [← heq]
  exact hmul

/-- 자연수 곱셈 단조성(우측). -/
theorem mul_le_mul_of_nonneg_right {a b c : R} (hab : le a b) (hc : le zero c) :
    le (mul a c) (mul b c) := by
  rw [mul_comm a c, mul_comm b c]
  exact mul_le_mul_of_nonneg_left hab hc

theorem ofNat_nonneg (n : Nat) : le zero (ofNat (R := R) n) := by
  induction n with
  | zero => exact le_refl zero
  | succ k ih =>
    have h := add_le_add ih (le_of_lt (zero_lt_one (R := R)))
    rw [zero_add] at h
    exact h

theorem ofNat_pos {n : Nat} (hn : 1 ≤ n) : lt zero (ofNat (R := R) n) := by
  cases n with
  | zero => cases hn
  | succ k =>
    have h := add_le_add_right (ofNat_nonneg (R := R) k) one
    rw [zero_add] at h
    exact lt_of_lt_of_le (zero_lt_one (R := R)) h

theorem two_pos : lt zero (two (R := R)) := by
  have h := add_lt_add_left (zero_lt_one (R := R)) one
  rw [add_zero] at h
  exact lt_of_lt_of_le zero_lt_one (le_of_lt h)

theorem two_ne_zero : two (R := R) ≠ zero :=
  (ne_of_lt two_pos).symm

/-- 유한 합 ∑_{j=0}^{n-1} f(j). -/
def finSum (n : Nat) (f : Nat → R) : R :=
  match n with
  | 0 => zero
  | k + 1 => add (finSum k f) (f k)

theorem finSum_le_finSum (n : Nat) (f g : Nat → R)
    (h : ∀ j, j < n → le (f j) (g j)) :
    le (finSum n f) (finSum n g) := by
  induction n with
  | zero => exact le_refl zero
  | succ k ih =>
    apply add_le_add
    · exact ih (fun j hj => h j (Nat.lt_succ_of_lt hj))
    · exact h k (Nat.lt_succ_self k)

theorem finSum_add (n : Nat) (f g : Nat → R) :
    finSum n (fun j => add (f j) (g j)) = add (finSum n f) (finSum n g) := by
  induction n with
  | zero =>
    change zero = add zero zero
    rw [zero_add]
  | succ k ih =>
    change add (finSum k (fun j => add (f j) (g j))) (add (f k) (g k))
         = add (add (finSum k f) (f k)) (add (finSum k g) (g k))
    rw [ih]
    exact add_add_add_comm (finSum k f) (finSum k g) (f k) (g k)

theorem finSum_mul_left (n : Nat) (c : R) (f : Nat → R) :
    finSum n (fun j => mul c (f j)) = mul c (finSum n f) := by
  induction n with
  | zero =>
    change zero = mul c zero
    rw [mul_zero]
  | succ k ih =>
    change add (finSum k (fun j => mul c (f j))) (mul c (f k))
         = mul c (add (finSum k f) (f k))
    rw [ih, ← left_distrib]

theorem finSum_nonneg (n : Nat) (f : Nat → R)
    (h : ∀ j, j < n → le zero (f j)) :
    le zero (finSum n f) := by
  induction n with
  | zero => exact le_refl zero
  | succ k ih =>
    have h1 := ih (fun j hj => h j (Nat.lt_succ_of_lt hj))
    have h2 := h k (Nat.lt_succ_self k)
    have h3 := add_le_add h1 h2
    rw [zero_add] at h3
    exact h3

end OrderedField

/-! ### Lean 4 정수(`Int`)에서의 직접 검산 정리 (미르 검증 명제 대응) -/

theorem int_parallelogram (u v : Int) :
    (u + v) * (u + v) + (u - v) * (u - v) = 2 * (u * u + v * v) := by
  grind

theorem int_strict_midpoint {u v : Int} (h : u ≠ v) :
    (u + v) * (u + v) < 2 * (u * u + v * v) := by
  have h1 := int_parallelogram u v
  have hdiff : u - v ≠ 0 := by omega
  have hpos : 0 < (u - v) * (u - v) := by
    have hlt_or_gt : u - v < 0 ∨ 0 < u - v := by omega
    rcases hlt_or_gt with hneg | hpos
    · have h2 : 0 < (-(u - v)) * (-(u - v)) := Int.mul_pos (by omega) (by omega)
      have heq : (-(u - v)) * (-(u - v)) = (u - v) * (u - v) := by grind
      omega
    · exact Int.mul_pos hpos hpos
  omega

end TetrationEnergy

/-
  TetrationEnergy/SobolevWeights.lean
  다중 차수 에너지(j^4 가중합)가 낮은 차수 테일러 모멘트 X_k^2(j^2 가중합)를
  무조건 지배한다는 유한 합 정리와 비교 함수 꼬리합(∑ 1/j^4 ≤ 2)의 망원급수 증명.
-/
import TetrationEnergy.Algebra

namespace TetrationEnergy

open OrderedField

/-- 자연수 가중치 지배 (미르 Lean 4 검증 명제). -/
theorem nat_weight_dominance (j : Nat) (hj : 1 ≤ j) :
    j * j ≤ (j * j) * (j * j) ∧
    j * j * ((j + 1) * (j + 1)) ≤ ((j + 1) * (j + 1)) * ((j + 1) * (j + 1)) :=
  And.intro
    (Nat.le_mul_of_pos_right (j * j) (Nat.mul_pos hj hj))
    (Nat.mul_le_mul_right ((j + 1) * (j + 1)) (Nat.mul_le_mul (Nat.le_succ j) (Nat.le_succ j)))

/-- 자연수 단조성의 순서체 이동. -/
theorem ofNat_le_ofNat {R : Type} [OrderedField R] {a b : Nat} (h : a ≤ b) :
    le (ofNat (R := R) a) (ofNat (R := R) b) := by
  induction h with
  | refl => exact le_refl _
  | @step m _ ih =>
    have h1 := add_le_add ih (le_of_lt (zero_lt_one (R := R)))
    rw [add_zero] at h1
    exact le_trans ih (by
      have h2 := add_le_add_left (le_of_lt (zero_lt_one (R := R))) (ofNat (R := R) m)
      rw [add_zero] at h2
      exact h2)

theorem ofNat_add {R : Type} [OrderedField R] (a b : Nat) :
    ofNat (R := R) (a + b) = add (ofNat a) (ofNat b) := by
  induction b with
  | zero =>
    change ofNat a = add (ofNat a) zero
    rw [add_zero]
  | succ k ih =>
    change add (ofNat (a + k)) one = add (ofNat a) (add (ofNat k) one)
    rw [ih, add_assoc]

theorem ofNat_mul {R : Type} [OrderedField R] (a b : Nat) :
    ofNat (R := R) (a * b) = mul (ofNat a) (ofNat b) := by
  induction b with
  | zero =>
    change zero = mul (ofNat a) zero
    rw [mul_zero]
  | succ k ih =>
    rw [Nat.mul_succ, ofNat_add, ih]
    change add (mul (ofNat a) (ofNat k)) (ofNat a) = mul (ofNat a) (add (ofNat k) one)
    rw [left_distrib, mul_one]

/-- 순서체에서의 j^2 ≤ j^4 및 j^2 (j+1)^2 ≤ (j+1)^4. -/
theorem weight_dominance {R : Type} [OrderedField R] (j : Nat) (hj : 1 ≤ j) :
    le (sq (ofNat (R := R) j)) (sq (sq (ofNat (R := R) j))) ∧
    le (mul (sq (ofNat (R := R) j)) (sq (ofNat (R := R) (j + 1))))
       (sq (sq (ofNat (R := R) (j + 1)))) := by
  have hnat := nat_weight_dominance j hj
  refine ⟨?_, ?_⟩
  · have h := ofNat_le_ofNat (R := R) hnat.1
    unfold sq
    simpa only [ofNat_mul] using h
  · have h := ofNat_le_ofNat (R := R) hnat.2
    unfold sq
    simpa only [ofNat_mul] using h

/-- 1부터 n까지의 합 ∑_{j=1}^{n} f(j). -/
def sum1To {R : Type} [OrderedField R] (n : Nat) (f : Nat → R) : R :=
  finSum n (fun idx => f (idx + 1))

/-- 인덱스 이동: ∑_{j=1}^{k-1} f(j+1) ≤ ∑_{j=1}^{k} f(j) (음이 아닌 항). -/
theorem sum1To_shift_le {R : Type} [OrderedField R] (k : Nat) (f : Nat → R)
    (hnonneg : ∀ j, 1 ≤ j → le zero (f j)) :
    le (sum1To (k - 1) (fun j => f (j + 1))) (sum1To k f) := by
  cases k with
  | zero =>
    unfold sum1To finSum
    exact le_refl zero
  | succ m =>
    simp only [Nat.add_sub_cancel]
    induction m with
    | zero =>
      change le zero (add zero (f 1))
      rw [zero_add]
      exact hnonneg 1 (Nat.le_refl 1)
    | succ r ih =>
      -- sum1To (r+1) (f(·+1)) = sum1To r (f(·+1)) + f(r+2)
      -- sum1To (r+2) f        = sum1To (r+1) f     + f(r+2)
      unfold sum1To at ih ⊢
      change le (add (finSum r (fun idx => f (idx + 1 + 1))) (f (r + 1 + 1)))
                (add (finSum (r + 1) (fun idx => f (idx + 1))) (f (r + 1 + 1)))
      exact add_le_add_right ih (f (r + 1 + 1))

/-- 핵심 소볼레프 유한 합 정리:
    a j ≥ 0 (j차 L^2 정규화 미분), b j ≥ 0 (m에서의 j차 테일러 계수 |c_{k,j}|)가
    1차원 소볼레프 부등식 b j ≤ a j + cY * (j + 1) * a (j + 1)을 만족하면,
    ∑_{j=1}^{k-1} j^2 b_j^2 ≤ 2(1 + cY^2) ∑_{j=1}^{k} j^4 a_j^2 가 무조건 성립한다. -/
theorem sobolev_weighted_sum_bound {R : Type} [OrderedField R]
    (k : Nat) (cY : R) (a b : Nat → R)
    (hcY : le zero cY)
    (ha : ∀ j, le zero (a j))
    (hb : ∀ j, le zero (b j))
    (hsob : ∀ j, 1 ≤ j → j < k →
      le (b j) (add (a j) (mul cY (mul (ofNat (j + 1)) (a (j + 1)))))) :
    le (sum1To (k - 1) (fun j => mul (sq (ofNat j)) (sq (b j))))
       (mul (mul two (add one (sq cY)))
            (sum1To k (fun j => mul (sq (sq (ofNat j))) (sq (a j))))) := by
  -- 1단계: 각 항 j (1 ≤ j ≤ k-1)에 대해 j^2 b_j^2 ≤ 2 j^4 a_j^2 + 2 cY^2 (j+1)^4 a_{j+1}^2
  have hterm : ∀ idx, idx < k - 1 →
      le (mul (sq (ofNat (idx + 1))) (sq (b (idx + 1))))
         (add (mul two (mul (sq (sq (ofNat (idx + 1)))) (sq (a (idx + 1)))))
              (mul (mul two (sq cY))
                   (mul (sq (sq (ofNat (idx + 2)))) (sq (a (idx + 2)))))) := by
    intro idx hidx
    let j := idx + 1
    have hj1 : 1 ≤ j := Nat.succ_le_succ (Nat.zero_le idx)
    have hjk : j < k := by omega
    have hdom := weight_dominance (R := R) j hj1
    have hle_b := hsob j hj1 hjk
    let u := a j
    let v := mul cY (mul (ofNat (j + 1)) (a (j + 1)))
    have hu : le zero u := ha j
    have hv : le zero v :=
      mul_nonneg hcY (mul_nonneg (ofNat_nonneg (j + 1)) (ha (j + 1)))
    have hbuv : le (b j) (add u v) := hle_b
    have hsq_b : le (sq (b j)) (sq (add u v)) := by
      unfold sq
      have h1 := mul_le_mul_of_nonneg_left hbuv (hb j)
      have h2 := mul_le_mul_of_nonneg_right hbuv (by
        have h3 := add_le_add hu hv
        rw [zero_add] at h3
        exact h3)
      exact le_trans h1 h2
    have hsq2 : le (sq (b j)) (mul two (add (sq u) (sq v))) :=
      le_trans hsq_b (sq_add_le_two_mul_add_sq u v)
    have hmul_j2 : le (mul (sq (ofNat j)) (sq (b j)))
                      (mul (sq (ofNat j)) (mul two (add (sq u) (sq v)))) :=
      mul_le_mul_of_nonneg_left hsq2 (sq_nonneg (ofNat j))
    have hexpand :
        mul (sq (ofNat j)) (mul two (add (sq u) (sq v))) =
        add (mul two (mul (sq (ofNat j)) (sq (a j))))
            (mul (mul two (sq cY))
                 (mul (mul (sq (ofNat j)) (sq (ofNat (j + 1)))) (sq (a (j + 1))))) := by
      have hvsq : sq v = mul (sq cY) (mul (sq (ofNat (j + 1))) (sq (a (j + 1)))) := by
        show mul (mul cY (mul (ofNat (j + 1)) (a (j + 1))))
                 (mul cY (mul (ofNat (j + 1)) (a (j + 1))))
           = mul (mul cY cY) (mul (mul (ofNat (j + 1)) (ofNat (j + 1))) (mul (a (j + 1)) (a (j + 1))))
        rw [mul_mul_mul_comm cY (mul (ofNat (j + 1)) (a (j + 1))) cY (mul (ofNat (j + 1)) (a (j + 1)))]
        rw [mul_mul_mul_comm (ofNat (j + 1)) (a (j + 1)) (ofNat (j + 1)) (a (j + 1))]
      rw [hvsq, left_distrib, left_distrib]
      have hL1 : mul (sq (ofNat j)) (mul two (sq u)) =
                 mul two (mul (sq (ofNat j)) (sq (a j))) := by
        show mul (sq (ofNat j)) (mul two (sq (a j))) = mul two (mul (sq (ofNat j)) (sq (a j)))
        rw [← mul_assoc, mul_comm (sq (ofNat j)) two, mul_assoc]
      have hL2 : mul (sq (ofNat j)) (mul two (mul (sq cY) (mul (sq (ofNat (j + 1))) (sq (a (j + 1)))))) =
                 mul (mul two (sq cY)) (mul (mul (sq (ofNat j)) (sq (ofNat (j + 1)))) (sq (a (j + 1)))) := by
        rw [← mul_assoc (sq (ofNat j)) two, mul_comm (sq (ofNat j)) two, mul_assoc two (sq (ofNat j))]
        rw [← mul_assoc (sq (ofNat j)) (sq cY), mul_comm (sq (ofNat j)) (sq cY), mul_assoc (sq cY) (sq (ofNat j))]
        rw [← mul_assoc two (sq cY), ← mul_assoc (sq (ofNat j)) (sq (ofNat (j + 1))) (sq (a (j + 1)))]
      rw [hL1, hL2]
    rw [hexpand] at hmul_j2
    have hp1 : le (mul two (mul (sq (ofNat j)) (sq (a j))))
                  (mul two (mul (sq (sq (ofNat j))) (sq (a j)))) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hdom.1 (sq_nonneg (a j)))
        (le_of_lt two_pos)
    have hp2 : le (mul (mul two (sq cY))
                       (mul (mul (sq (ofNat j)) (sq (ofNat (j + 1)))) (sq (a (j + 1)))))
                  (mul (mul two (sq cY))
                       (mul (sq (sq (ofNat (j + 1)))) (sq (a (j + 1))))) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hdom.2 (sq_nonneg (a (j + 1))))
        (mul_nonneg (le_of_lt two_pos) (sq_nonneg cY))
    exact le_trans hmul_j2 (add_le_add hp1 hp2)
  -- 2단계: 1..k-1에 대해 합산
  unfold sum1To
  have hsum1 := finSum_le_finSum (k - 1)
    (fun idx => mul (sq (ofNat (idx + 1))) (sq (b (idx + 1))))
    (fun idx => add (mul two (mul (sq (sq (ofNat (idx + 1)))) (sq (a (idx + 1)))))
                    (mul (mul two (sq cY))
                         (mul (sq (sq (ofNat (idx + 2)))) (sq (a (idx + 2))))))
    hterm
  rw [finSum_add, finSum_mul_left, finSum_mul_left] at hsum1
  let F : Nat → R := fun j => mul (sq (sq (ofNat j))) (sq (a j))
  have hFnonneg : ∀ j, 1 ≤ j → le zero (F j) := fun j _ =>
    mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hpart1 : le (finSum (k - 1) (fun idx => F (idx + 1))) (finSum k (fun idx => F (idx + 1))) := by
    cases k with
    | zero => exact le_refl zero
    | succ m =>
      simp only [Nat.add_sub_cancel]
      change le (finSum m (fun idx => F (idx + 1)))
                (add (finSum m (fun idx => F (idx + 1))) (F (m + 1)))
      have h := add_le_add_left (hFnonneg (m + 1) (Nat.succ_le_succ (Nat.zero_le m)))
                                (finSum m (fun idx => F (idx + 1)))
      rw [add_zero] at h
      exact h
  have hpart2 : le (finSum (k - 1) (fun idx => F (idx + 2))) (finSum k (fun idx => F (idx + 1))) :=
    sum1To_shift_le k F hFnonneg
  have hcomb := add_le_add
    (mul_le_mul_of_nonneg_left hpart1 (le_of_lt two_pos))
    (mul_le_mul_of_nonneg_left hpart2 (mul_nonneg (le_of_lt two_pos) (sq_nonneg cY)))
  have hrhs_eq :
      add (mul two (finSum k (fun idx => F (idx + 1))))
          (mul (mul two (sq cY)) (finSum k (fun idx => F (idx + 1))))
      = mul (mul two (add one (sq cY))) (finSum k (fun idx => F (idx + 1))) := by
    rw [← right_distrib, left_distrib, mul_one]
  rw [hrhs_eq] at hcomb
  exact le_trans hsum1 hcomb

/-- 비교 함수 꼬리합의 자연수 망원급수 핵심 부등식:
    j ≥ 2이면 j * (j - 1) ≤ j^4 (따라서 1/j^4 ≤ 1/(j-1) - 1/j, 합하면 ∑_{j=1}^k 1/j^4 ≤ 2). -/
theorem nat_quartic_telescoping_step (j : Nat) (hj : 2 ≤ j) :
    j * (j - 1) ≤ (j * j) * (j * j) := by
  have hj1 : 1 ≤ j := Nat.le_trans (by decide : 1 ≤ 2) hj
  have h1 : j * (j - 1) ≤ j * j := Nat.mul_le_mul_left j (Nat.sub_le j 1)
  have h2 : j * j ≤ (j * j) * (j * j) := (nat_weight_dominance j hj1).1
  exact Nat.le_trans h1 h2

/-- 유리수 역수 부등식(순서체 버전): 0 < a ≤ b 이면 b⁻¹ ≤ a⁻¹. -/
theorem inv_le_inv_of_le {R : Type} [OrderedField R] {a b : R}
    (ha : lt zero a) (hab : le a b) : le (inv b) (inv a) := by
  have hb : lt zero b := lt_of_lt_of_le ha hab
  have ha_ne : a ≠ zero := (ne_of_lt ha).symm
  have hb_ne : b ≠ zero := (ne_of_lt hb).symm
  have hinv_a_pos : lt zero (inv a) := by
    rcases le_total zero (inv a) with h | h
    · rw [lt_iff_le_not_le]
      refine ⟨h, ?_⟩
      intro h0
      have hzero : inv a = zero := le_antisymm h0 h
      have h1 := mul_inv_cancel ha_ne
      rw [hzero, mul_zero] at h1
      exact ne_of_lt zero_lt_one h1
    · have h1 := mul_le_mul_of_nonneg_left h (le_of_lt ha)
      rw [mul_zero, mul_inv_cancel ha_ne] at h1
      exfalso
      exact ((lt_iff_le_not_le zero one).mp zero_lt_one).2 h1
  have hinv_b_pos : lt zero (inv b) := by
    rcases le_total zero (inv b) with h | h
    · rw [lt_iff_le_not_le]
      refine ⟨h, ?_⟩
      intro h0
      have hzero : inv b = zero := le_antisymm h0 h
      have h1 := mul_inv_cancel hb_ne
      rw [hzero, mul_zero] at h1
      exact ne_of_lt zero_lt_one h1
    · have h1 := mul_le_mul_of_nonneg_left h (le_of_lt hb)
      rw [mul_zero, mul_inv_cancel hb_ne] at h1
      exfalso
      exact ((lt_iff_le_not_le zero one).mp zero_lt_one).2 h1
  have hstep := mul_le_mul_of_nonneg_left hab (le_of_lt (mul_pos hinv_a_pos hinv_b_pos))
  have hlhs : mul (mul (inv a) (inv b)) a = inv b := by
    rw [mul_comm (inv a) (inv b), mul_assoc (inv b) (inv a) a, mul_comm (inv a) a]
    rw [mul_inv_cancel ha_ne, mul_one]
  have hrhs : mul (mul (inv a) (inv b)) b = inv a := by
    rw [mul_assoc (inv a) (inv b) b, mul_comm (inv b) b, mul_inv_cancel hb_ne, mul_one]
  rw [hlhs, hrhs] at hstep
  exact hstep

/-- 망원급수 항등식: n ≥ 1에 대해 (n*(n+1))⁻¹ = n⁻¹ - (n+1)⁻¹. -/
theorem inv_mul_succ_eq_sub {R : Type} [OrderedField R] (n : Nat) (hn : 1 ≤ n) :
    inv (mul (ofNat (R := R) n) (ofNat (R := R) (n + 1))) =
    sub (inv (ofNat (R := R) n)) (inv (ofNat (R := R) (n + 1))) := by
  have hn_pos : lt zero (ofNat (R := R) n) := ofNat_pos hn
  have hnp_pos : lt zero (ofNat (R := R) (n + 1)) := ofNat_pos (Nat.le_succ_of_le hn)
  have hn_ne : ofNat (R := R) n ≠ zero := (ne_of_lt hn_pos).symm
  have hnp_ne : ofNat (R := R) (n + 1) ≠ zero := (ne_of_lt hnp_pos).symm
  have hprod_ne : mul (ofNat (R := R) n) (ofNat (R := R) (n + 1)) ≠ zero :=
    (ne_of_lt (mul_pos hn_pos hnp_pos)).symm
  -- 양변에 n*(n+1)을 곱하면 둘 다 1이 됨을 보인다
  have hmul :
      mul (mul (ofNat (R := R) n) (ofNat (R := R) (n + 1)))
          (sub (inv (ofNat (R := R) n)) (inv (ofNat (R := R) (n + 1)))) = one := by
    unfold sub
    rw [left_distrib, mul_neg]
    have h1 : mul (mul (ofNat (R := R) n) (ofNat (R := R) (n + 1))) (inv (ofNat (R := R) n))
            = ofNat (n + 1) := by
      rw [mul_comm (ofNat n) (ofNat (n + 1)), mul_assoc, mul_inv_cancel hn_ne, mul_one]
    have h2 : mul (mul (ofNat (R := R) n) (ofNat (R := R) (n + 1))) (inv (ofNat (R := R) (n + 1)))
            = ofNat n := by
      rw [mul_assoc, mul_inv_cancel hnp_ne, mul_one]
    rw [h1, h2]
    change add (add (ofNat n) one) (neg (ofNat n)) = one
    rw [add_comm (ofNat n) one, add_assoc one (ofNat n) (neg (ofNat n)), add_right_neg, add_zero]
  have hinv_eq := congrArg (mul (inv (mul (ofNat (R := R) n) (ofNat (R := R) (n + 1))))) hmul
  rw [← mul_assoc, mul_comm (inv _) (mul _ _), mul_inv_cancel hprod_ne, one_mul, mul_one] at hinv_eq
  exact hinv_eq.symm

/-- 핵심 꼬리합 상한 정리: 모든 k ≥ 1에 대해 ∑_{j=1}^{k} 1/j^4 ≤ 2 - 1/k ≤ 2. -/
theorem sum_inv_quartic_le_two {R : Type} [OrderedField R] (k : Nat) (hk : 1 ≤ k) :
    le (sum1To k (fun j => inv (sq (sq (ofNat (R := R) j))))) two := by
  have hstrong : ∀ m : Nat, 1 ≤ m →
      le (sum1To m (fun j => inv (sq (sq (ofNat (R := R) j)))))
         (sub two (inv (ofNat (R := R) m))) := by
    intro m hm
    induction m with
    | zero => cases hm
    | succ r ih =>
      cases r with
      | zero =>
        change le (add zero (inv (sq (sq (ofNat (R := R) 1))))) (sub two (inv (ofNat (R := R) 1)))
        unfold sq sub two
        rw [zero_add]
        have h1 : ofNat (R := R) 1 = one := by
          change add zero one = one
          exact zero_add one
        rw [h1, one_mul, one_mul]
        have hinv1 : inv (one (R := R)) = one := by
          have h := mul_inv_cancel (ne_of_lt (zero_lt_one (R := R))).symm
          rw [one_mul] at h
          exact h
        rw [hinv1, add_assoc, add_right_neg, add_zero]
        exact le_refl one
      | succ s =>
        have hr1 : 1 ≤ s + 1 := Nat.succ_le_succ (Nat.zero_le s)
        have ih' := ih hr1
        -- sum1To (s+2) = sum1To (s+1) + 1/(s+2)^4
        unfold sum1To at ih' ⊢
        change le (add (finSum (s + 1) (fun idx => inv (sq (sq (ofNat (idx + 1))))))
                       (inv (sq (sq (ofNat (s + 2))))))
                  (sub two (inv (ofNat (s + 2))))
        have hstep_nat := nat_quartic_telescoping_step (s + 2) (by omega)
        have hstep_R : le (mul (ofNat (R := R) (s + 1)) (ofNat (R := R) (s + 2)))
                          (sq (sq (ofNat (R := R) (s + 2)))) := by
          have h := ofNat_le_ofNat (R := R) hstep_nat
          have heq : (s + 2) - 1 = s + 1 := rfl
          rw [heq] at h
          unfold sq
          simp only [ofNat_mul] at h
          rw [mul_comm (ofNat (s + 1)) (ofNat (s + 2))]
          exact h
        have hpos_prod : lt zero (mul (ofNat (R := R) (s + 1)) (ofNat (R := R) (s + 2))) :=
          mul_pos (ofNat_pos hr1) (ofNat_pos (by omega))
        have hinv_le := inv_le_inv_of_le hpos_prod hstep_R
        rw [inv_mul_succ_eq_sub (s + 1) hr1] at hinv_le
        have hcomb := add_le_add ih' hinv_le
        have htelescope :
            add (sub two (inv (ofNat (R := R) (s + 1))))
                (sub (inv (ofNat (R := R) (s + 1))) (inv (ofNat (R := R) (s + 2))))
            = sub two (inv (ofNat (R := R) (s + 2))) := by
          unfold sub
          rw [add_assoc two (neg (inv (ofNat (R := R) (s + 1))))
                        (add (inv (ofNat (R := R) (s + 1))) (neg (inv (ofNat (R := R) (s + 2)))))]
          rw [← add_assoc (neg (inv (ofNat (R := R) (s + 1))))
                          (inv (ofNat (R := R) (s + 1))) (neg (inv (ofNat (R := R) (s + 2))))]
          rw [add_left_neg, zero_add]
        rw [htelescope] at hcomb
        exact hcomb
  have h1 := hstrong k hk
  have hinv_pos : lt zero (inv (ofNat (R := R) k)) := by
    have hk_pos := ofNat_pos (R := R) hk
    have hk_ne := (ne_of_lt hk_pos).symm
    rcases le_total zero (inv (ofNat (R := R) k)) with h | h
    · rw [lt_iff_le_not_le]
      refine ⟨h, ?_⟩
      intro h0
      have hzero : inv (ofNat (R := R) k) = zero := le_antisymm h0 h
      have hmul := mul_inv_cancel hk_ne
      rw [hzero, mul_zero] at hmul
      exact ne_of_lt zero_lt_one hmul
    · have hmul := mul_le_mul_of_nonneg_left h (le_of_lt hk_pos)
      rw [mul_zero, mul_inv_cancel hk_ne] at hmul
      exfalso
      exact ((lt_iff_le_not_le zero one).mp zero_lt_one).2 hmul
  have hle_two : le (sub two (inv (ofNat (R := R) k))) two := by
    apply le_of_sub_nonneg
    unfold sub
    rw [add_comm two (neg (inv (ofNat k)))]
    -- Wait: sub two (two + -x) = x
    have hEq : add two (neg (add (neg (inv (ofNat (R := R) k))) two)) = inv (ofNat (R := R) k) := by
      have hneg_add : neg (add (neg (inv (ofNat (R := R) k))) two)
                    = add (neg two) (inv (ofNat (R := R) k)) := by
        apply neg_eq_of_add_eq_zero
        rw [add_assoc (neg (inv (ofNat (R := R) k))) two (add (neg two) (inv (ofNat (R := R) k)))]
        rw [← add_assoc two (neg two) (inv (ofNat (R := R) k))]
        rw [add_right_neg, zero_add, add_left_neg]
      rw [hneg_add, ← add_assoc, add_right_neg, zero_add]
    rw [hEq]
    exact le_of_lt hinv_pos
  exact le_trans h1 hle_two

end TetrationEnergy

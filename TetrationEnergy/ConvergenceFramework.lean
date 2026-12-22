/-
  TetrationEnergy/ConvergenceFramework.lean
  순수 실수 다중 차수 에너지(Real Multi-Order Energy)에 의한
  크네저 테트레이션 수렴 정리의 전체 논리 구조.

  크네저 해의 허용성은 모형에, 점 추정과 노트 VIII 전달은 개별 정리의 가설에 명시한다.
  기존 정리 이름의 unconditional은 이 가설 아래에서 별도 모멘트 상한이 필요 없다는 뜻이다.
-/
import TetrationEnergy.Algebra
import TetrationEnergy.Geometry
import TetrationEnergy.SobolevWeights

namespace TetrationEnergy

open OrderedField

/-- 순수 실수 다중 차수 에너지 변분 모형.
    실수 에너지 정의(admissible, derivNorm, energyAt)에는 복소 고정점이나 크네저 함수가 전혀 쓰이지 않는다. -/
structure RealMultiOrderModel (R : Type) [OrderedField R] where
  /-- 함수 공간 (예: H^k[0,1]) -/
  Fn : Type
  /-- 아핀 볼록 결합 (중점) -/
  mid : Fn → Fn → Fn
  /-- 순수 실수 k차 접합 허용 집합 A_k -/
  admissible : Nat → Fn → Prop
  /-- 구간 [0,1]에서의 j차 L^2 정규화 미분 크기: ||g^(j)||_2 / j! -/
  derivNorm : Fn → Nat → R
  /-- m ∈ (0,1)에서의 j차 테일러 계수 크기: |g^(j)(m)| / j! * Y^j -/
  taylorCoeff : Fn → Nat → R
  /-- 크네저 속도 G_* 와의 구간 [0,1] 최대 오차 ||g - G_*||_∞ -/
  supErr : Fn → R
  /-- 고정점 허수부 Y > 0 및 그 역수 invY = 1/Y -/
  Y : R
  invY : R
  Y_pos : lt zero Y
  Y_inv : mul Y invY = one
  /-- 크네저 속도 G_* -/
  kneser : Fn
  /-- k차 다중 에너지 기준 로그 항 L_k = log k > 0 -/
  logScale : Nat → R
  logScale_pos : ∀ k, 3 ≤ k → lt zero (logScale k)
  /-- 허용 집합의 중점 닫힘과 정규화 미분의 비음성 -/
  mid_admissible : ∀ k g₁ g₂, admissible k g₁ → admissible k g₂ → admissible k (mid g₁ g₂)
  derivNorm_nonneg : ∀ g j, le zero (derivNorm g j)
  taylorCoeff_nonneg : ∀ g j, le zero (taylorCoeff g j)
  /-- 엄격 중점 볼록성 (L^2 노름과 g(0)=1 조건): g₁ ≠ g₂이면 어떤 j ∈ {1..k}에서 엄격히 작아짐 -/
  mid_deriv_le : ∀ g₁ g₂ j,
    le (sq (derivNorm (mid g₁ g₂) j))
       (mul (inv two) (add (sq (derivNorm g₁ j)) (sq (derivNorm g₂ j))))
  mid_deriv_strict : ∀ k g₁ g₂, 3 ≤ k → admissible k g₁ → admissible k g₂ → g₁ ≠ g₂ →
    ∃ j, 1 ≤ j ∧ j ≤ k ∧
      lt (sq (derivNorm (mid g₁ g₂) j))
         (mul (inv two) (add (sq (derivNorm g₁ j)) (sq (derivNorm g₂ j))))
  /-- 크네저 해의 허용성 -/
  kneser_admissible : ∀ k, admissible k kneser
  k0 : Nat
  k0_ge_three : 3 ≤ k0

namespace RealMultiOrderModel

variable {R : Type} [OrderedField R] (M : RealMultiOrderModel R)

/-- 거듭제곱 r^j. -/
def pow (r : R) : Nat → R
  | 0 => one
  | n + 1 => mul r (pow r n)

/-- 고정 스케일 λ > 0 에서의 순수 실수 다중 에너지 Q_{k, λ}(g) (정규화 인자 (log k)^2 곱하기 전). -/
def quadEnergy (k : Nat) (lam : R) (g : M.Fn) : R :=
  sum1To k (fun j => mul (sq (sq (ofNat j))) (sq (mul (M.derivNorm g j) (pow (inv lam) j))))

/-- 최소해의 기준: λ > 0 에서 허용 에너지 한계 (log k)^2 이하를 달성하며,
    어떤 허용 함수도 더 작은 에너지(또는 같은 λ에서 엄격히 작은 에너지)를 갖지 못한다. -/
def IsOptimalAt (k : Nat) (lam : R) (g : M.Fn) : Prop :=
  M.admissible k g ∧
  le (M.quadEnergy k lam g) (sq (M.logScale k)) ∧
  ∀ h, M.admissible k h → le (M.quadEnergy k lam g) (M.quadEnergy k lam h)

theorem pow_nonneg {r : R} (hr : le zero r) (n : Nat) : le zero (pow r n) := by
  induction n with
  | zero => exact le_of_lt zero_lt_one
  | succ k ih => exact mul_nonneg hr ih

theorem pow_pos {r : R} (hr : lt zero r) (n : Nat) : lt zero (pow r n) := by
  induction n with
  | zero => exact zero_lt_one
  | succ k ih => exact mul_pos hr ih

theorem pow_eq_rec (r : R) (n : Nat) :
    pow r n = Nat.rec one (fun _ acc => mul r acc) n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    change mul r (pow r k) = mul r (Nat.rec one (fun _ acc => mul r acc) k)
    rw [ih]

theorem inv_inv_eq {a : R} (ha : a ≠ zero) : inv (inv a) = a := by
  have hinv_ne : inv a ≠ zero := by
    intro h0
    have h1 := mul_inv_cancel ha
    rw [h0, mul_zero] at h1
    exact ne_of_lt zero_lt_one h1
  have h1 := congrArg (mul a) (mul_inv_cancel hinv_ne)
  rw [← mul_assoc, mul_inv_cancel ha, one_mul, mul_one] at h1
  exact h1

theorem inv_Y_eq : inv M.invY = M.Y := by
  have hY_ne : M.Y ≠ zero := (ne_of_lt M.Y_pos).symm
  have h1 := congrArg (mul (inv M.Y)) M.Y_inv
  rw [← mul_assoc, mul_comm (inv M.Y) M.Y, mul_inv_cancel hY_ne, one_mul, mul_one] at h1
  rw [h1]
  exact inv_inv_eq hY_ne

theorem invY_pos : lt zero M.invY := by
  rcases le_total zero M.invY with h | h
  · rw [lt_iff_le_not_le]
    refine ⟨h, ?_⟩
    intro h0
    have hzero : M.invY = zero := le_antisymm h0 h
    have h1 := M.Y_inv
    rw [hzero, mul_zero] at h1
    exact ne_of_lt zero_lt_one h1
  · have h1 := mul_le_mul_of_nonneg_left h (le_of_lt M.Y_pos)
    rw [mul_zero, M.Y_inv] at h1
    exfalso
    exact ((lt_iff_le_not_le zero one).mp zero_lt_one).2 h1

/-- 유한 합에서 한 항이라도 엄격히 작고 나머지가 작거나 같으면 전체 합이 엄격히 작다. -/
theorem finSum_lt_finSum (n : Nat) (f g : Nat → R)
    (hle : ∀ j, j < n → le (f j) (g j))
    (hlt : ∃ j, j < n ∧ lt (f j) (g j)) :
    lt (finSum n f) (finSum n g) := by
  induction n with
  | zero =>
    rcases hlt with ⟨j, hj, _⟩
    cases hj
  | succ k ih =>
    rcases hlt with ⟨j0, hj0, hlt0⟩
    by_cases heq : j0 = k
    · subst heq
      have hhead := finSum_le_finSum j0 f g (fun j hj => hle j (Nat.lt_succ_of_lt hj))
      have h1 := add_le_add_right hhead (f j0)
      have h2 := add_lt_add_left hlt0 (finSum j0 g)
      exact lt_of_le_of_lt h1 h2
    · have hj0_lt : j0 < k := by omega
      have hhead := ih (fun j hj => hle j (Nat.lt_succ_of_lt hj)) ⟨j0, hj0_lt, hlt0⟩
      have htail := hle k (Nat.lt_succ_self k)
      have h1 := add_lt_add_right hhead (f k)
      have h2 := add_le_add_left htail (finSum k g)
      exact lt_of_lt_of_le h1 h2

/-- 정리 1 (최소해의 유일성):
    고정된 스케일 λ > 0에서 다중 에너지 최소해는 유일하다. -/
theorem minimizer_unique {k : Nat} {lam : R} {g₁ g₂ : M.Fn}
    (hk : 3 ≤ k) (hlam : lt zero lam)
    (h1 : M.IsOptimalAt k lam g₁) (h2 : M.IsOptimalAt k lam g₂) :
    g₁ = g₂ := by
  apply Classical.byContradiction
  intro hne
  have hmid_adm := M.mid_admissible k g₁ g₂ h1.1 h2.1
  have hinv_lam_pos : lt zero (inv lam) := by
    have hne0 := (ne_of_lt hlam).symm
    rcases le_total zero (inv lam) with h | h
    · rw [lt_iff_le_not_le]
      refine ⟨h, ?_⟩
      intro h0
      have hzero : inv lam = zero := le_antisymm h0 h
      have hm := mul_inv_cancel hne0
      rw [hzero, mul_zero] at hm
      exact ne_of_lt zero_lt_one hm
    · have hm := mul_le_mul_of_nonneg_left h (le_of_lt hlam)
      rw [mul_zero, mul_inv_cancel hne0] at hm
      exfalso
      exact ((lt_iff_le_not_le zero one).mp zero_lt_one).2 hm
  let w : Nat → R := fun j => mul (sq (sq (ofNat j))) (sq (pow (inv lam) j))
  have hw_pos : ∀ j, 1 ≤ j → lt zero (w j) := fun j hj =>
    mul_pos (mul_pos (mul_pos (ofNat_pos hj) (ofNat_pos hj))
                     (mul_pos (ofNat_pos hj) (ofNat_pos hj)))
            (mul_pos (pow_pos hinv_lam_pos j) (pow_pos hinv_lam_pos j))
  have hrew : ∀ g j,
      mul (sq (sq (ofNat j))) (sq (mul (M.derivNorm g j) (pow (inv lam) j)))
      = mul (w j) (sq (M.derivNorm g j)) := by
    intro g j
    show mul (sq (sq (ofNat j)))
             (mul (mul (M.derivNorm g j) (pow (inv lam) j)) (mul (M.derivNorm g j) (pow (inv lam) j)))
       = mul (mul (sq (sq (ofNat j))) (mul (pow (inv lam) j) (pow (inv lam) j)))
             (mul (M.derivNorm g j) (M.derivNorm g j))
    rw [mul_mul_mul_comm (M.derivNorm g j) (pow (inv lam) j) (M.derivNorm g j) (pow (inv lam) j)]
    rw [mul_comm (mul (M.derivNorm g j) (M.derivNorm g j)) (mul (pow (inv lam) j) (pow (inv lam) j))]
    rw [← mul_assoc]
  have hle_terms : ∀ idx, idx < k →
      le (mul (w (idx + 1)) (sq (M.derivNorm (M.mid g₁ g₂) (idx + 1))))
         (mul (inv two)
              (add (mul (w (idx + 1)) (sq (M.derivNorm g₁ (idx + 1))))
                   (mul (w (idx + 1)) (sq (M.derivNorm g₂ (idx + 1)))))) := by
    intro idx _
    have hj := M.mid_deriv_le g₁ g₂ (idx + 1)
    have hmul := mul_le_mul_of_nonneg_left hj
      (le_of_lt (hw_pos (idx + 1) (Nat.succ_le_succ (Nat.zero_le idx))))
    rw [← mul_assoc (w (idx + 1)) (inv two), mul_comm (w (idx + 1)) (inv two)] at hmul
    rw [mul_assoc (inv two) (w (idx + 1)), left_distrib] at hmul
    exact hmul
  rcases M.mid_deriv_strict k g₁ g₂ hk h1.1 h2.1 hne with ⟨j0, hj0_1, hj0_k, hj0_lt⟩
  have hlt_exists : ∃ idx, idx < k ∧
      lt (mul (w (idx + 1)) (sq (M.derivNorm (M.mid g₁ g₂) (idx + 1))))
         (mul (inv two)
              (add (mul (w (idx + 1)) (sq (M.derivNorm g₁ (idx + 1))))
                   (mul (w (idx + 1)) (sq (M.derivNorm g₂ (idx + 1)))))) := by
    refine ⟨j0 - 1, by omega, ?_⟩
    have hj0_eq : j0 - 1 + 1 = j0 := by omega
    rw [hj0_eq]
    have hpos_w := hw_pos j0 hj0_1
    -- w * a < w * b
    have hsub_pos : lt zero (sub (mul (inv two) (add (sq (M.derivNorm g₁ j0)) (sq (M.derivNorm g₂ j0))))
                                 (sq (M.derivNorm (M.mid g₁ g₂) j0))) := by
      have h := add_lt_add_right hj0_lt (neg (sq (M.derivNorm (M.mid g₁ g₂) j0)))
      rw [add_right_neg] at h
      exact h
    have hprod_pos := mul_pos hpos_w hsub_pos
    have hlt_w : lt (mul (w j0) (sq (M.derivNorm (M.mid g₁ g₂) j0)))
                    (mul (w j0) (mul (inv two) (add (sq (M.derivNorm g₁ j0)) (sq (M.derivNorm g₂ j0))))) := by
      unfold sub at hprod_pos
      rw [left_distrib, mul_neg] at hprod_pos
      have h := add_lt_add_right hprod_pos (mul (w j0) (sq (M.derivNorm (M.mid g₁ g₂) j0)))
      rw [zero_add, add_assoc, add_left_neg, add_zero] at h
      exact h
    rw [← mul_assoc (w j0) (inv two), mul_comm (w j0) (inv two),
        mul_assoc (inv two) (w j0), left_distrib] at hlt_w
    exact hlt_w
  have hstrict_sum := finSum_lt_finSum k _ _ hle_terms hlt_exists
  rw [finSum_mul_left, finSum_add] at hstrict_sum
  have hE_mid : M.quadEnergy k lam (M.mid g₁ g₂)
              = finSum k (fun idx => mul (w (idx + 1)) (sq (M.derivNorm (M.mid g₁ g₂) (idx + 1)))) := by
    unfold quadEnergy sum1To
    congr
    funext idx
    exact hrew (M.mid g₁ g₂) (idx + 1)
  have hE_g1 : M.quadEnergy k lam g₁
              = finSum k (fun idx => mul (w (idx + 1)) (sq (M.derivNorm g₁ (idx + 1)))) := by
    unfold quadEnergy sum1To
    congr
    funext idx
    exact hrew g₁ (idx + 1)
  have hE_g2 : M.quadEnergy k lam g₂
              = finSum k (fun idx => mul (w (idx + 1)) (sq (M.derivNorm g₂ (idx + 1)))) := by
    unfold quadEnergy sum1To
    congr
    funext idx
    exact hrew g₂ (idx + 1)
  rw [← hE_mid, ← hE_g1, ← hE_g2] at hstrict_sum
  have heq_E : M.quadEnergy k lam g₁ = M.quadEnergy k lam g₂ :=
    le_antisymm (h1.2.2 g₂ h2.1) (h2.2.2 g₁ h1.1)
  rw [← heq_E] at hstrict_sum
  have hhalf : mul (inv two) (add (M.quadEnergy k lam g₁) (M.quadEnergy k lam g₁))
             = M.quadEnergy k lam g₁ := by
    have h2x : add (M.quadEnergy k lam g₁) (M.quadEnergy k lam g₁)
             = mul two (M.quadEnergy k lam g₁) := by
      unfold two
      rw [right_distrib, one_mul]
    rw [h2x, ← mul_assoc, mul_comm (inv two) two, mul_inv_cancel two_ne_zero, one_mul]
  rw [hhalf] at hstrict_sum
  have hmin := h1.2.2 (M.mid g₁ g₂) hmid_adm
  exact ((lt_iff_le_not_le _ _).mp hstrict_sum).2 hmin

/-- 기존 4차 감쇠 경로에서만 쓰는 추가 자료. 공통 모형에는 요구하지 않는다. -/
structure FourthDecay where
  C_star : R
  C_star_nonneg : le zero C_star
  kneser_cauchy_bound : ∀ j, 1 ≤ j →
    le (mul (M.derivNorm M.kneser j) (Nat.rec one (fun _ acc => mul M.Y acc) j))
       (mul C_star (inv (sq (sq (ofNat j)))))
  logScale_dominates : ∀ k, M.k0 ≤ k →
    le (mul two (sq C_star)) (sq (M.logScale k))

/-- 정리 2 (크네저 경쟁 상한):
    k ≥ k0 이면 크네저 속도 G_* 자체가 λ = 1/Y 에서 다중 에너지 상한 (log k)^2 이하를 만족한다. -/
theorem kneser_satisfies_energy_bound (D : M.FourthDecay) {k : Nat} (hk : M.k0 ≤ k) :
    le (M.quadEnergy k M.invY M.kneser) (sq (M.logScale k)) := by
  have hk1 : 1 ≤ k := Nat.le_trans (Nat.le_trans (by decide : 1 ≤ 3) M.k0_ge_three) hk
  unfold quadEnergy
  have hinvY := M.inv_Y_eq
  -- 각 항 j에서 j^4 (derivNorm G_* j * Y^j)^2 ≤ C_*^2 / j^4
  have hterm : ∀ idx, idx < k →
      le (mul (sq (sq (ofNat (idx + 1))))
              (sq (mul (M.derivNorm M.kneser (idx + 1)) (pow (inv M.invY) (idx + 1)))))
         (mul (sq D.C_star) (inv (sq (sq (ofNat (idx + 1)))))) := by
    intro idx _
    let j := idx + 1
    have hj1 : 1 ≤ j := Nat.succ_le_succ (Nat.zero_le idx)
    rw [hinvY, pow_eq_rec]
    have hcb := D.kneser_cauchy_bound j hj1
    have hlhs_nn : le zero (mul (M.derivNorm M.kneser j) (Nat.rec one (fun _ acc => mul M.Y acc) j)) := by
      have hp := pow_nonneg (le_of_lt M.Y_pos) j
      rw [pow_eq_rec] at hp
      exact mul_nonneg (M.derivNorm_nonneg M.kneser j) hp
    have hinv_j4_pos : lt zero (inv (sq (sq (ofNat (R := R) j)))) := by
      have hj4_pos : lt zero (sq (sq (ofNat (R := R) j))) :=
        mul_pos (mul_pos (ofNat_pos hj1) (ofNat_pos hj1))
                (mul_pos (ofNat_pos hj1) (ofNat_pos hj1))
      have hj4_ne := (ne_of_lt hj4_pos).symm
      rcases le_total zero (inv (sq (sq (ofNat (R := R) j)))) with h | h
      · rw [lt_iff_le_not_le]
        refine ⟨h, ?_⟩
        intro h0
        have hzero := le_antisymm h0 h
        have hm := mul_inv_cancel hj4_ne
        rw [hzero, mul_zero] at hm
        exact ne_of_lt zero_lt_one hm
      · have hm := mul_le_mul_of_nonneg_left h (le_of_lt hj4_pos)
        rw [mul_zero, mul_inv_cancel hj4_ne] at hm
        exfalso
        exact ((lt_iff_le_not_le zero one).mp zero_lt_one).2 hm
    have hrhs_nn : le zero (mul D.C_star (inv (sq (sq (ofNat (R := R) j))))) :=
      mul_nonneg D.C_star_nonneg (le_of_lt hinv_j4_pos)
    have hsq_le : le (sq (mul (M.derivNorm M.kneser j) (Nat.rec one (fun _ acc => mul M.Y acc) j)))
                     (sq (mul D.C_star (inv (sq (sq (ofNat j)))))) := by
      unfold sq
      exact le_trans (mul_le_mul_of_nonneg_left hcb hlhs_nn)
                     (mul_le_mul_of_nonneg_right hcb hrhs_nn)
    have hmul_j4 := mul_le_mul_of_nonneg_left hsq_le (sq_nonneg (sq (ofNat (R := R) j)))
    have hj4_ne : sq (sq (ofNat (R := R) j)) ≠ zero :=
      (ne_of_lt (mul_pos (mul_pos (ofNat_pos hj1) (ofNat_pos hj1))
                         (mul_pos (ofNat_pos hj1) (ofNat_pos hj1)))).symm
    have hsimp :
        mul (sq (sq (ofNat (R := R) j))) (sq (mul D.C_star (inv (sq (sq (ofNat (R := R) j))))))
        = mul (sq D.C_star) (inv (sq (sq (ofNat (R := R) j)))) := by
      let J4 := sq (sq (ofNat (R := R) j))
      show mul J4 (mul (mul D.C_star (inv J4)) (mul D.C_star (inv J4)))
         = mul (mul D.C_star D.C_star) (inv J4)
      rw [mul_mul_mul_comm D.C_star (inv J4) D.C_star (inv J4)]
      rw [← mul_assoc J4 (mul D.C_star D.C_star), mul_comm J4 (mul D.C_star D.C_star)]
      rw [mul_assoc (mul D.C_star D.C_star) J4]
      rw [← mul_assoc J4 (inv J4) (inv J4), mul_inv_cancel hj4_ne, one_mul]
    rw [hsimp] at hmul_j4
    exact hmul_j4
  have hsum := finSum_le_finSum k _ _ hterm
  rw [finSum_mul_left] at hsum
  have htail : le (sum1To k (fun j => inv (sq (sq (ofNat (R := R) j))))) two :=
    sum_inv_quartic_le_two k hk1
  have h2 := mul_le_mul_of_nonneg_left htail (sq_nonneg D.C_star)
  rw [mul_comm (sq D.C_star) two] at h2
  exact le_trans (le_trans hsum h2) (D.logScale_dominates k hk)

/-- 허용 함수마다 필요한 점 추정. -/
def PointBound (k : Nat) (g : M.Fn) : Prop :=
  ∀ j, 1 ≤ j → j < k →
    le (M.taylorCoeff g j)
       (add (mul (M.derivNorm g j) (Nat.rec one (fun _ acc => mul M.Y acc) j))
            (mul M.invY (mul (ofNat (j + 1))
                           (mul (M.derivNorm g (j + 1))
                                (Nat.rec one (fun _ acc => mul M.Y acc) (j + 1))))))

def LowBound (k : Nat) (g : M.Fn) : Prop :=
  le (sum1To (k - 1) (fun j => mul (sq (ofNat j)) (sq (M.taylorCoeff g j))))
     (mul (mul two (add one (sq M.invY))) (sq (M.logScale k)))

/-- 복소 전달은 모형과 분리한다. 고정 차수 최소화, 유일성과 에너지 비교에는 필요하지 않다. -/
structure Transfer where
  decay : Nat → R
  note8_transfer : ∀ k g, M.k0 ≤ k → M.admissible k g →
    le (M.quadEnergy k M.invY g) (sq (M.logScale k)) →
    M.LowBound k g → le (M.supErr g) (decay k)
  decay_to_zero : ∀ eps, lt zero eps → ∃ K, ∀ k, K ≤ k → lt (decay k) eps

/-- 에너지 상한만으로 얻는 저차 모멘트 상한. 최적성은 필요하지 않다. -/
theorem low_degree_of_energy_bound {k : Nat} {g : M.Fn}
    (hp : M.PointBound k g)
    (hE_le : le (M.quadEnergy k M.invY g) (sq (M.logScale k))) :
    le (sum1To (k - 1) (fun j => mul (sq (ofNat j)) (sq (M.taylorCoeff g j))))
       (mul (mul two (add one (sq M.invY))) (sq (M.logScale k))) := by
  let a : Nat → R := fun j => mul (M.derivNorm g j) (Nat.rec one (fun _ acc => mul M.Y acc) j)
  have ha_nn : ∀ j, le zero (a j) := fun j => by
    show le zero (mul (M.derivNorm g j) (Nat.rec one (fun _ acc => mul M.Y acc) j))
    rw [← pow_eq_rec]
    exact mul_nonneg (M.derivNorm_nonneg g j) (pow_nonneg (le_of_lt M.Y_pos) j)
  have hsob_sum := sobolev_weighted_sum_bound k M.invY a (M.taylorCoeff g)
    (le_of_lt M.invY_pos) ha_nn (M.taylorCoeff_nonneg g) hp
  have hE_eq : sum1To k (fun j => mul (sq (sq (ofNat j))) (sq (a j))) = M.quadEnergy k M.invY g := by
    unfold quadEnergy sum1To
    congr
    funext idx
    show mul (sq (sq (ofNat (idx + 1))))
             (sq (mul (M.derivNorm g (idx + 1)) (Nat.rec one (fun _ acc => mul M.Y acc) (idx + 1))))
       = mul (sq (sq (ofNat (idx + 1))))
             (sq (mul (M.derivNorm g (idx + 1)) (pow (inv M.invY) (idx + 1))))
    rw [M.inv_Y_eq, pow_eq_rec]
  rw [hE_eq] at hsob_sum
  have hfac_nn : le zero (mul two (add one (sq M.invY))) := by
    have h1 : le zero (add one (sq M.invY)) := by
      have h := add_le_add (le_of_lt zero_lt_one) (sq_nonneg M.invY)
      rw [zero_add] at h
      exact h
    exact mul_nonneg (le_of_lt two_pos) h1
  exact le_trans hsob_sum (mul_le_mul_of_nonneg_left hE_le hfac_nn)

/-- 정리 3. 고정 스케일 최소해에 대한 저차 모멘트 상한. -/
theorem unconditional_low_degree_bound {k : Nat} {g : M.Fn}
    (_hk : M.k0 ≤ k) (hp : M.PointBound k g)
    (hopt : M.IsOptimalAt k M.invY g) :
    le (sum1To (k - 1) (fun j => mul (sq (ofNat j)) (sq (M.taylorCoeff g j))))
       (mul (mul two (add one (sq M.invY))) (sq (M.logScale k))) := by
  have hE_le : le (M.quadEnergy k M.invY g) (sq (M.logScale k)) :=
    hopt.2.1
  exact M.low_degree_of_energy_bound hp hE_le

/-- 모형의 전달 부등식과 감쇠 가정 아래 허용성과 에너지 상한을 수렴으로 옮긴다. -/
theorem convergence_of_energy_bound_after (N : Nat)
    (T : M.Transfer) (g : Nat → M.Fn)
    (hp : ∀ k, M.k0 ≤ k → M.PointBound k (g k))
    (hbound : ∀ k, N ≤ k → M.k0 ≤ k → M.admissible k (g k) ∧
      le (M.quadEnergy k M.invY (g k)) (sq (M.logScale k))) :
    ∀ eps, lt zero eps → ∃ K, ∀ k, K ≤ k → lt (M.supErr (g k)) eps := by
  intro eps heps
  rcases T.decay_to_zero eps heps with ⟨K0, hK0⟩
  refine ⟨Nat.max N (Nat.max M.k0 K0), ?_⟩
  intro k hN
  have hk := Nat.le_trans (Nat.le_max_right N (Nat.max M.k0 K0)) hN
  have hk_k0 : M.k0 ≤ k := Nat.le_trans (Nat.le_max_left M.k0 K0) hk
  have hk_K0 : K0 ≤ k := Nat.le_trans (Nat.le_max_right M.k0 K0) hk
  obtain ⟨hadm, hE_le⟩ := hbound k (Nat.le_trans (Nat.le_max_left _ _) hN) hk_k0
  have hX_le := M.low_degree_of_energy_bound (hp k hk_k0) hE_le
  have herr := T.note8_transfer k (g k) hk_k0 hadm hE_le hX_le
  exact lt_of_le_of_lt herr (hK0 k hk_K0)

theorem convergence_of_energy_bound
    (T : M.Transfer) (g : Nat → M.Fn)
    (hp : ∀ k, M.k0 ≤ k → M.PointBound k (g k))
    (hbound : ∀ k, M.k0 ≤ k → M.admissible k (g k) ∧
      le (M.quadEnergy k M.invY (g k)) (sq (M.logScale k))) :
    ∀ eps, lt zero eps → ∃ K, ∀ k, K ≤ k → lt (M.supErr (g k)) eps :=
  M.convergence_of_energy_bound_after 0 T g hp (fun k _ => hbound k)

/-- 정리 4. 모형 가정 아래 고정 스케일 최소해에 대한 오차 상한. -/
theorem unconditional_kneser_convergence
    (T : M.Transfer) (g : Nat → M.Fn)
    (hp : ∀ k, M.k0 ≤ k → M.PointBound k (g k))
    (hopt : ∀ k, M.k0 ≤ k → M.IsOptimalAt k M.invY (g k)) :
    ∀ eps, lt zero eps → ∃ K, ∀ k, K ≤ k → lt (M.supErr (g k)) eps := by
  exact M.convergence_of_energy_bound T g hp fun k hk =>
    ⟨(hopt k hk).1, (hopt k hk).2.1⟩

end RealMultiOrderModel

end TetrationEnergy

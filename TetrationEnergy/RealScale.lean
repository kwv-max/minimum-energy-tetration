import Mathlib.Analysis.SpecialFunctions.Log.Basic
import TetrationEnergy.ConvergenceFramework

/-! Mathlib 실수 위의 다중 에너지와 가변 스케일 문제.
모형의 해석학 가설과 최소해 존재는 여기서 가정으로 남긴다. -/

set_option autoImplicit false
noncomputable section

namespace TetrationEnergy.RealScale

open Filter
open scoped Topology

/-- 기존 추상 모형에 Mathlib 실수의 연산과 순서를 공급한다. -/
instance realOrderedField : TetrationEnergy.OrderedField ℝ where
  zero := 0
  one := 1
  add := (· + ·)
  neg := Neg.neg
  mul := (· * ·)
  inv := Inv.inv
  le := (· ≤ ·)
  lt := (· < ·)
  add_comm := add_comm
  add_assoc := add_assoc
  zero_add := zero_add
  add_left_neg := neg_add_cancel
  mul_comm := mul_comm
  mul_assoc := mul_assoc
  one_mul := one_mul
  left_distrib := mul_add
  le_refl := le_refl
  le_trans := fun h h' => le_trans h h'
  le_antisymm := fun h h' => le_antisymm h h'
  le_total := le_total
  lt_iff_le_not_le := fun _ _ => lt_iff_le_not_ge
  add_le_add_left := fun h _ => add_le_add le_rfl h
  mul_nonneg := fun h h' => mul_nonneg h h'
  mul_pos := fun h h' => mul_pos h h'
  zero_lt_one := zero_lt_one
  mul_inv_cancel := fun h => mul_inv_cancel₀ h

theorem cast_eq (j : ℕ) : (OrderedField.ofNat j : ℝ) = (j : ℝ) := by
  induction j with
  | zero => rw [Nat.cast_zero]; rfl
  | succ n ih =>
    change (OrderedField.ofNat n : ℝ) + 1 = ↑(n + 1)
    rw [ih, Nat.cast_succ]

theorem power_eq (a : ℝ) (j : ℕ) : RealMultiOrderModel.pow a j = a ^ j := by
  induction j with
  | zero => exact (pow_zero a).symm
  | succ n ih =>
    change a * RealMultiOrderModel.pow a n = a ^ (n + 1)
    rw [ih, pow_succ']

theorem sum_eq (k : ℕ) (f : ℕ → ℝ) :
    OrderedField.finSum k f = ∑ i ∈ Finset.range k, f i := by
  induction k with
  | zero => simp [OrderedField.finSum]; rfl
  | succ n ih =>
    change OrderedField.finSum n f + f n = _
    rw [ih, Finset.sum_range_succ]

/-- 실제 자연로그를 쓰면 경쟁 상한의 문턱을 넘는 시작 차수가 존재한다.
이는 추상 모형의 k0 자체를 지정하지 않는다. -/
theorem log_dominates (C : ℝ) :
    ∃ K : ℕ, 3 ≤ K ∧ ∀ k : ℕ, K ≤ k → 2 * C ^ 2 ≤ (Real.log (k : ℝ)) ^ 2 := by
  have h : Tendsto (fun k : ℕ => Real.log (k : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hd := h.eventually (eventually_ge_atTop (max 1 (2 * C ^ 2)))
  obtain ⟨K, hK⟩ := eventually_atTop.1 hd
  refine ⟨max 3 K, le_max_left _ _, fun k hk => ?_⟩
  have hh : max 1 (2 * C ^ 2) ≤ Real.log (k : ℝ) := hK k ((le_max_right _ _).trans hk)
  obtain ⟨h₁, h₂⟩ := max_le_iff.mp hh
  exact h₂.trans (le_self_pow₀ h₁ (by decide : (2 : ℕ) ≠ 0))

variable (M : RealMultiOrderModel ℝ)

/-- 기존 재귀식이 실제 실수 유한합과 일치한다. 합의 차수는 1부터 k까지다. -/
theorem quadEnergy_eq (k : ℕ) (r : ℝ) (g : M.Fn) :
    M.quadEnergy k r g =
      ∑ i ∈ Finset.range k, (↑(i + 1) : ℝ) ^ 4 *
        (M.derivNorm g (i + 1) * (r⁻¹) ^ (i + 1)) ^ 2 := by
  unfold RealMultiOrderModel.quadEnergy sum1To
  rw [sum_eq]
  apply Finset.sum_congr rfl
  intro i _
  dsimp only
  rw [cast_eq, power_eq]
  rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, pow_two, pow_two, pow_two]
  rfl

/-- 양의 스케일을 키우면 에너지는 증가하지 않는다. -/
theorem quadEnergy_antitone (k : ℕ) (g : M.Fn) {r s : ℝ} (hr : 0 < r) (hrs : r ≤ s) :
    M.quadEnergy k s g ≤ M.quadEnergy k r g := by
  rw [quadEnergy_eq, quadEnergy_eq]
  apply Finset.sum_le_sum
  intro i _
  have hd : 0 ≤ M.derivNorm g (i + 1) := M.derivNorm_nonneg g _
  have hs := hr.trans_le hrs
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg (Nat.cast_nonneg _) _)
  apply pow_le_pow_left₀ (mul_nonneg hd (pow_nonneg (inv_pos.mpr hs).le _))
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (inv_pos.mpr hs).le (inv_anti₀ hr hrs) _) hd

/-- 주어진 스케일에서의 허용 조건. -/
def Feasible (k : ℕ) (r : ℝ) (g : M.Fn) : Prop :=
  0 < r ∧ M.admissible k g ∧ M.quadEnergy k r g ≤ (Real.log (k : ℝ)) ^ 2

/-- 함수와 스케일을 함께 바꿔 허용되는 가장 작은 양의 스케일을 찾는다. -/
def IsLeastScale (k : ℕ) (r : ℝ) (g : M.Fn) : Prop :=
  Feasible M k r g ∧ ∀ s h, Feasible M k s h → r ≤ s

/-- 크네저 비교함수로 최소 스케일을 제어하고 기준 스케일로 옮긴다. -/
theorem leastScale_bound {k : ℕ} {r : ℝ} {g : M.Fn}
    (hc : M.quadEnergy k M.invY M.kneser ≤ (Real.log (k : ℝ)) ^ 2)
    (hmin : IsLeastScale M k r g) :
    r ≤ M.invY ∧ M.quadEnergy k M.invY g ≤ (Real.log (k : ℝ)) ^ 2 := by
  have hr := hmin.2 M.invY M.kneser ⟨M.invY_pos, M.kneser_admissible k, hc⟩
  exact ⟨hr, (quadEnergy_antitone M k g hmin.1.1 hr).trans hmin.1.2.2⟩

/-- 모형의 해석학 가정 아래, 가변 스케일 최소해의 비음수 오차가 0으로 수렴한다. -/
theorem leastScale_tendsto (r : ℕ → ℝ) (g : ℕ → M.Fn)
    (T : M.Transfer) (hp : ∀ k, M.k0 ≤ k → M.PointBound k (g k))
    (hlog : ∀ k, M.k0 ≤ k → M.logScale k = Real.log (k : ℝ))
    (hmin : ∀ k, M.k0 ≤ k → IsLeastScale M k (r k) (g k))
    (hc : ∀ᶠ k in atTop, M.quadEnergy k M.invY M.kneser ≤ (Real.log (k : ℝ)) ^ 2)
    (herr : ∀ k, M.k0 ≤ k → 0 ≤ M.supErr (g k)) :
    Tendsto (fun k => M.supErr (g k)) atTop (𝓝 0) := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 hc
  have bound := M.convergence_of_energy_bound_after N T g hp (by
    intro k hn hk
    refine ⟨(hmin k hk).1.2.1, ?_⟩
    change M.quadEnergy k M.invY (g k) ≤ M.logScale k * M.logScale k
    rw [hlog k hk, ← pow_two]
    exact (leastScale_bound M (hN k hn) (hmin k hk)).2)
  refine Metric.tendsto_atTop.mpr ?_
  intro ε hε
  obtain ⟨K, hK⟩ := bound ε hε
  refine ⟨max K M.k0, fun k hk => ?_⟩
  obtain ⟨h₁, h₂⟩ := max_le_iff.mp hk
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (herr k h₂)]
  exact hK k h₁

/-- 더 작은 에너지가 가능하면 연속성으로 스케일도 더 줄일 수 있다. -/
theorem optimal_of_least {k : ℕ} {r : ℝ} {g : M.Fn}
    (hlog : M.logScale k = Real.log (k : ℝ)) (hm : IsLeastScale M k r g) :
    M.IsOptimalAt k r g := by
  refine ⟨hm.1.2.1, ?_, ?_⟩
  · change M.quadEnergy k r g ≤ M.logScale k * M.logScale k
    rw [hlog, ← pow_two]
    exact hm.1.2.2
  intro h ha
  change M.quadEnergy k r g ≤ M.quadEnergy k r h
  by_contra! hf
  have hlt := hf.trans_le hm.1.2.2
  have hc : ContinuousAt (fun s : ℝ => M.quadEnergy k s h) r := by
    simp only [quadEnergy_eq]
    have ht (n : ℕ) : ContinuousAt (fun s : ℝ => ∑ i ∈ Finset.range n,
          (↑(i + 1) : ℝ) ^ 4 * (M.derivNorm h (i + 1) * (s⁻¹) ^ (i + 1)) ^ 2) r := by
      induction n with
      | zero => simp only [Finset.range_zero, Finset.sum_empty]; exact continuousAt_const
      | succ n ih =>
        simp only [Finset.sum_range_succ]
        have hi : ContinuousAt (fun s : ℝ => s⁻¹) r := continuousAt_id.inv₀ hm.1.1.ne'
        exact ih.add (continuousAt_const.mul
          ((continuousAt_const.mul (hi.pow (n+1))).pow 2))
    exact ht k
  have hx : ∀ᶠ s : ℝ in 𝓝[<] r, 0 < s ∧ M.quadEnergy k s h < (Real.log (k : ℝ)) ^ 2 :=
    ((lt_mem_nhds hm.1.1).and (hc.eventually (gt_mem_nhds hlt))).filter_mono nhdsWithin_le_nhds
  obtain ⟨s, ⟨hs, hs'⟩, hslt⟩ := (hx.and self_mem_nhdsWithin).exists
  exact (not_le.mpr hslt) (hm.2 s h ⟨hs, ha, hs'.le⟩)

/-- 주어진 차수에서 최소 스케일과 그때의 함수가 모두 유일하다. -/
theorem unique_pair {k : ℕ} {r s : ℝ} {g h : M.Fn} (hk : 3 ≤ k)
    (hlog : M.logScale k = Real.log (k : ℝ)) (hm : IsLeastScale M k r g)
    (hn : IsLeastScale M k s h) : r = s ∧ g = h := by
  have hrs := le_antisymm (hm.2 s h hn.1) (hn.2 r g hm.1)
  subst s
  exact ⟨rfl, M.minimizer_unique hk hm.1.1 (optimal_of_least M hlog hm) (optimal_of_least M hlog hn)⟩
end TetrationEnergy.RealScale

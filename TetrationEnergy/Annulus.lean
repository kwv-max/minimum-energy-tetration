import TetrationEnergy.JetTransfer

/-! 정수 거듭제곱만 사용하는 두 원 사이의 감쇠 전달. -/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Decay
open Set Metric Filter Topology

private lemma exchange (k n : ℕ) (b : ℝ) :
    Real.exp (k*b) ^ n = Real.exp (n*b) ^ k := by
  rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
  congr 1
  ring

theorem annulus {F : ℂ → ℂ} {x z : ℂ} {A r ρ R b δ : ℝ} {k n : ℕ}
    (hd : Differentiable ℂ F) (ha : 0 ≤ A) (hr : 0 < r) (hR : 0 < R)
    (hn : n ≠ 0) (hb : δ ≤ b) (hi : R ≤ r * Real.exp (n*b))
    (ho : ρ * Real.exp (n*δ) ≤ R)
    (h₁ : ∀ w ∈ closedBall x r, ‖F w‖ ≤ A / Real.exp (k*b))
    (h₂ : ∀ w ∈ closedBall x R, ‖F w‖ ≤ A)
    (hz : z ∈ closedBall x ρ) (hρ : ρ ≤ R) :
    ‖F z‖ ≤ A / Real.exp (k*δ) := by
  by_cases h : dist z x ≤ r
  · exact (h₁ z h).trans (div_le_div_of_nonneg_left ha (Real.exp_pos _)
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg _))))
  let U := {w : ℂ | r ≤ dist w x ∧ dist w x ≤ R}
  let J := fun w : ℂ => F w ^ n / (w-x)^k
  have hc : IsClosed U := (isClosed_le continuous_const (by fun_prop : Continuous
    (fun w : ℂ => dist w x))).inter (isClosed_le (by fun_prop : Continuous (fun w : ℂ => dist w x)) continuous_const)
  have hU : Bornology.IsBounded U := isBounded_closedBall.subset
    (show U ⊆ closedBall x R from fun w hw => hw.2)
  have hj : DiffContOnCl ℂ J U := by
    apply DifferentiableOn.diffContOnCl
    rw [hc.closure_eq]
    intro w hw
    have hne := sub_ne_zero.mpr (dist_pos.mp (hr.trans_le hw.1))
    exact (((hd w).pow n).div (((differentiableAt_id.sub_const x)).pow k)
      (pow_ne_zero _ hne)).differentiableWithinAt
  have eq (w : ℂ) (hw : w ∈ U) :
      ‖J w‖ ≤ A^n / R^k ↔ ‖F w‖^n * R^k ≤ A^n * dist w x ^ k := by
    unfold J
    rw [norm_div,norm_pow,norm_pow,← dist_eq_norm]
    exact div_le_div_iff₀ (pow_pos (hr.trans_le hw.1) _) (pow_pos hR _)
  have front : ∀ w ∈ frontier U, ‖J w‖ ≤ A^n / R^k := by
    intro w hw
    have hw' : w ∈ U := hc.closure_eq ▸ frontier_subset_closure hw
    rw [eq w hw']
    by_cases hw₁ : dist w x ≤ r
    · have ht := (le_div_iff₀ (Real.exp_pos _)).mp (h₁ w hw₁)
      have hl := hi.trans (mul_le_mul_of_nonneg_right hw'.1 (Real.exp_pos _).le)
      apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hR.le hl k) (by positivity :
        0 ≤ ‖F w‖^n)).trans
      rw [mul_pow, ← exchange, ← mul_assoc, mul_right_comm, ← mul_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ht n) (by positivity)
    have he : dist w x = R := by
      apply hw'.2.eq_or_lt.resolve_right
      intro hlt
      apply hw.2
      exact interior_maximal (show {v : ℂ | r < dist v x ∧ dist v x < R} ⊆ U from
        fun v hv => ⟨hv.1.le,hv.2.le⟩)
        ((isOpen_lt continuous_const (by fun_prop : Continuous (fun v : ℂ => dist v x))).inter
          (isOpen_lt (by fun_prop : Continuous (fun w : ℂ => dist w x)) continuous_const)) ⟨lt_of_not_ge hw₁,hlt⟩
    rw [he]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (h₂ w hw'.2) n)
      (by positivity)
  have hz' : z ∈ U := ⟨(lt_of_not_ge h).le,(mem_closedBall.mp hz).trans hρ⟩
  have hh := (eq z hz').mp (Complex.norm_le_of_forall_mem_frontier_norm_le hU hj front
    (subset_closure hz'))
  rw [le_div_iff₀ (Real.exp_pos _)]
  apply le_of_pow_le_pow_left₀ hn ha
  apply le_of_mul_le_mul_right _ (pow_pos hR k)
  rw [mul_pow, mul_right_comm]
  apply (mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ Real.exp (k*δ)^n)).trans
  rw [mul_assoc,exchange,← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    ((mul_le_mul_of_nonneg_right (mem_closedBall.mp hz) (Real.exp_pos _).le).trans ho) k)
    (by positivity)

end TetrationEnergy.Decay

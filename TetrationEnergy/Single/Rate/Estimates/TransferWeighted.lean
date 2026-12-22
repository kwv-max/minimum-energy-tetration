import TetrationEnergy.Single.Rate.Estimates.TransferBound
import TetrationEnergy.Single.Rate.Rescale.WeightLimits

/-! A uniform bound with the boundary weight gives the same power in
every fixed-order real derivative. Only the bound on the two fields
needs the target exponent. -/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Rate
open Set Filter Topology Metric Jets
variable {L κ T d u δ s B : ℝ} {X U W H S : ℂ → ℂ} {D : ℝ → ℝ}
variable {φ : ℕ → ℕ} {v : ∀ i, Data (φ i)} {c : ℕ → ℝ}

theorem compact_rate_of_controlled {F : ℕ → ℂ → ℂ} {q C : ℝ} (hC : 0 < C)
    (hb : ∀ᶠ n in atTop, Controlled T q (C * decay s n) (F n)) :
    ∀ K, K ⊆ disk → IsCompact K → ∃ M > (0:ℝ),
      ∀ᶠ n in atTop, ∀ w ∈ K, ‖F n w‖ ≤ M * decay s n := by
  intro K hk hK
  obtain ⟨M,hM,hm⟩ := window_inverse_bound T q hk hK
  refine ⟨C*M,mul_pos hC hM,?_⟩
  filter_upwards [hb] with n hn
  intro w hw
  apply (hn.norm_le (hk hw)).trans
  rw [div_eq_mul_inv,mul_right_comm C M]
  exact mul_le_mul_of_nonneg_left (hm w hw) hn.nonneg

/-- No relation between ν and s is needed. The exponentially small
remainder tolerates arbitrarily many polynomial factors. -/
theorem jet_bound_of_controlled (h : Atlas L κ T d u δ X U W D) (hL : 0 < L)
    (hs : Profile L T d X H S) (hr : ∀ x ∈ Icc (0:ℝ) 1, H x = ↑(D 0 / D x))
    (v : ∀ n, Data n) (f : ℕ → ℝ → ℝ)
    (hf : ∀ n, EqOn (f n) (v n).raw.value (Icc 0 1))
    {B ν q s : ℝ} (ht : ∀ᶠ n in atTop, κ^(n+1)*‖(v n).tail‖ ≤ B * decay ν n)
    (hb : ∃ C > (0:ℝ), ∀ᶠ n in atTop,
      Controlled T q (C * decay s n) (first X S (v n)) ∧
      Controlled T q (C * decay s n) (second L X S (v n))) (j : ℕ) :
    ∃ C > (0:ℝ), ∀ᶠ n in atTop, ∀ x ∈ Icc (0:ℝ) 1,
      |iteratedDerivWithin j (f n) (Icc 0 1) x -
        iteratedDerivWithin j (fun t => D 0 / D t) (Icc 0 1) x| ≤ C * decay s n := by
  obtain ⟨C,hC,hb⟩ := hb
  exact jet_bound_of_tail_on h hL hs hr isOpen_ball Subset.rfl isOpen_ball Subset.rfl h.segment
    v f hf ht (compact_rate_of_controlled (F := fun n => first X S (v n)) hC
      (hb.mono fun _ hn => hn.1)) (compact_rate_of_controlled
      (F := fun n => second L X S (v n)) hC (hb.mono fun _ hn => hn.2)) j

end TetrationEnergy.Single.Rate


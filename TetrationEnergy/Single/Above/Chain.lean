import TetrationEnergy.Single.Above.Join

/-! Iteration of one interval with a common third-order jet at its endpoints. -/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Above
open Real Set Filter Topology


structure Seed (L : ℝ) where
  w : ℝ → Data
  reg : ∀ x ∈ Icc (0:ℝ) 1, Regular w x
  glue : w 1 = push L (w 0)
  zero : (w 0).slope = 0
  positive : ∀ x ∈ Icc (0:ℝ) 1, 0 < (w x).curve

namespace Seed
variable {L x : ℝ} (s : Seed L)

def chain (x : ℝ) : Data := (push L)^[⌊x⌋₊] (s.w (x-⌊x⌋₊))

theorem chain_step (hx : 0 ≤ x) : s.chain (x+1) = push L (s.chain x) := by
  rw [chain,chain,Nat.floor_add_one hx,Nat.cast_add_one,add_sub_add_right_eq_sub,
    Function.iterate_succ_apply']

theorem chain_base (hx : x ∈ Icc (0:ℝ) 1) : s.chain x = s.w x := by
  rcases hx.2.eq_or_lt with h|h
  · subst x
    simp [chain,s.glue]
  · simp [chain,Nat.floor_eq_zero.mpr h]

theorem chain_at_one (hl : 0 < L) : Regular s.chain 1 := by
  have hu := s.reg 1 (by norm_num)
  have he := s.chain_base (show (1:ℝ) ∈ Icc 0 1 by norm_num)
  have hv : Regular (fun t => push L (s.w (t+(-1)))) 1 :=
    Regular.next (Regular.shift (s.reg _ (by norm_num))) hl
  apply hu.join hv _ _ he
  · simp [he,s.glue]
  · filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (lt_mem_nhds zero_lt_one)] with t ht h₀
    exact s.chain_base ⟨h₀.le,ht⟩
  · filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds (by norm_num : (1:ℝ)<2))] with t ht h₂
    have h : t+(-1) ∈ Icc (0:ℝ) 1 := ⟨by linarith [show 1 ≤ t from ht],by linarith⟩
    have hh := s.chain_step h.1
    rw [s.chain_base h,neg_add_cancel_right] at hh
    exact hh

theorem chain_reg (hl : 0 < L) (hx : 0 < x) : Regular s.chain x := by
  obtain ⟨n,hn⟩ := exists_nat_ge x
  induction n generalizing x with
  | zero => simp only [Nat.cast_zero] at hn; linarith
  | succ n ih =>
    rw [Nat.cast_succ] at hn
    rcases lt_trichotomy x 1 with h|h|h
    · refine (s.reg x ⟨hx.le,h.le⟩).congr ?_
      filter_upwards [Icc_mem_nhds hx h] with t ht
      exact s.chain_base ht
    · exact h.symm ▸ s.chain_at_one hl
    have hh := ih (x:=x+(-1)) (by linarith) (by linarith)
    refine (Regular.next (Regular.shift hh) hl).congr ?_
    filter_upwards [lt_mem_nhds h] with t ht
    simpa only [neg_add_cancel_right] using s.chain_step (show 0 ≤ t+(-1) by linarith)
end Seed

end TetrationEnergy.Single.Above

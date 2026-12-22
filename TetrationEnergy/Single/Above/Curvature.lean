import TetrationEnergy.Single.Above.Graph

/-! Strict convexity on one unit interval starting at the minimum speed propagates in both directions. -/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Above
open Real Set Filter Topology


variable {b x L : ℝ} {W : ℝ → Data}

structure Centered (W : ℝ → Data) (b : ℝ) : Prop where
  inside : -2 < b
  flat : (W b).slope = 0
  curved : ∀ x ∈ Icc b (b+1), 0 < (W x).curve

namespace Graph
variable (g : Graph L W)
include g

theorem increasing_slope (c : Centered W b) :
    StrictMonoOn (fun t => (W t).slope) (Icc b (b+1)) := by
  have hr (t : ℝ) (ht : t ∈ Icc b (b+1)) := g.reg t (c.inside.trans_le ht.1)
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
    (fun t ht => (hr t ht).slope.continuousAt.continuousWithinAt)
  intro t ht
  have h := interior_subset ht
  rw [(hr t h).slope.deriv]
  exact c.curved t h

theorem forward (hl : 0 < L) (c : Centered W b) (hx : b ≤ x) :
    0 ≤ (W x).slope ∧ 0 < (W x).curve := by
  obtain ⟨n,hn⟩ := exists_nat_ge (x-b)
  have hbase (t : ℝ) (ht : t ∈ Icc b (b+1)) :
      0 ≤ (W t).slope ∧ 0 < (W t).curve :=
    ⟨c.flat.symm.le.trans ((g.increasing_slope c).monotoneOn
      (left_mem_Icc.mpr (by linarith)) ht ht.1),c.curved t ht⟩
  induction n generalizing x with
  | zero => rw [Nat.cast_zero] at hn; exact hbase x ⟨hx,by linarith⟩
  | succ n ih =>
    rw [Nat.cast_succ] at hn
    by_cases h : x ≤ b+1
    · exact hbase x ⟨hx,h⟩
    have ht : -2 < x-1 := by linarith [c.inside]
    obtain ⟨hs,hc⟩ := ih (x:=x-1) (by linarith) (by linarith)
    have he := g.step _ ht
    rw [sub_add_cancel] at he
    rw [he]
    have hp := mul_pos hl (g.reg _ ht).pos
    exact ⟨add_nonneg hs hp.le,add_pos_of_pos_of_nonneg hc (mul_nonneg hp.le hs)⟩

theorem factor_deriv (hx : -2 < x) :
    HasDerivAt (fun t => exp (L*(W t).val)*(W t).slope)
      (exp (L*(W x).val)*(W (x+1)).curve) x := by
  have h := g.reg x hx
  have hd := ((h.value.const_mul L).exp).mul h.slope
  rw [g.step _ hx]
  simp only [push]
  convert hd using 1 <;> first | rfl | ring

theorem curvature (hl : 0 < L) (c : Centered W b) (hx : -2 < x) :
    0 < (W x).curve := by
  obtain ⟨n,hn⟩ := exists_nat_ge (b-x)
  induction n generalizing x with
  | zero =>
    rw [Nat.cast_zero] at hn
    exact (g.forward hl c (by linarith : b ≤ x)).2
  | succ n ih =>
    rw [Nat.cast_succ] at hn
    rcases le_or_gt b x with h|h
    · exact (g.forward hl c h).2
    have hi : StrictMonoOn (fun t => exp (L*(W t).val)*(W t).slope) (Icc x b) := by
      have hr (t : ℝ) (ht : t ∈ Icc x b) := g.factor_deriv (hx.trans_le ht.1)
      apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
        (fun t ht => (hr t ht).continuousAt.continuousWithinAt)
      intro t ht
      have hh := interior_subset ht
      rw [(hr _ hh).deriv]
      exact mul_pos (exp_pos _) (ih (x:=t+1) (by linarith [hh.1]) (by linarith [hh.1]))
    have hb := hi (left_mem_Icc.mpr h.le) (right_mem_Icc.mpr h.le) h
    simp only [c.flat,mul_zero] at hb
    have hs := neg_of_mul_neg_right hb (exp_pos _).le
    have hv := mul_neg_of_pos_of_neg (mul_pos hl (g.reg x hx).pos) hs
    have hu := ih (x:=x+1) (by linarith) (by linarith)
    rw [g.step _ hx] at hu
    exact lt_trans hu (add_lt_of_neg_right _ hv)

end Graph

end TetrationEnergy.Single.Above

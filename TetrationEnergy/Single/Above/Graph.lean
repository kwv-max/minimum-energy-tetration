import TetrationEnergy.Single.Above.Pull

/-! A normalized graph on the full real height interval, without a positivity assumption on the seed value. -/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Above
open Real Set Filter Topology


variable {x L : ℝ} {W : ℝ → Data}

structure Graph (L : ℝ) (W : ℝ → Data) : Prop where
  reg : ∀ x > -2, Regular W x
  step : ∀ x > -2, W (x+1) = push L (W x)
  start : (W (-1)).val = 0

theorem Graph.solution (g : Graph L W) :
    HeightSolution L (fun h => (W h).val) := by
  have hh (x : ℝ) (hx : -2 < x) :
      (W (x+1)).val = exp (L*(W x).val) := by rw [g.step _ hx]; rfl
  have h₀ : (W 0).val = 1 := by
    simpa [g.start] using hh (-1) (by norm_num)
  have h₁ : (W 1).val = exp L := by simpa [h₀] using hh 0 (by norm_num)
  have hc : ContinuousOn (fun h => (W h).val) (Ioi (-2)) :=
    fun t ht => (g.reg t ht).value.continuousAt.continuousWithinAt
  refine ⟨hc,strictMonoOn_of_deriv_pos (convex_Ioi _) hc ?_,g.start,h₀,h₁,hh⟩
  intro t ht
  have hd := g.reg t (interior_subset ht)
  rw [hd.value.deriv]
  exact hd.pos

namespace Seed
variable (s : Seed L)

theorem realize (hl : 0 < L) (hb : -1 < log L) :
    ∃ (W : ℝ → Data) (b : ℝ), Graph L W ∧ -2 < b ∧
      ∀ x ∈ Icc (0:ℝ) 1, W (b+x) = s.w x := by
  obtain ⟨n,r,hr,he⟩ := s.normalizer hl hb
  have hv (x : ℝ) (hx : -2 < x) : knot L n < (s.chain (x+(2+r))).val := by
    rw [← he]
    exact s.chain_strict hl hr.1.le (show 0 ≤ x+(2+r) by linarith [hr.1]) (by linarith)
  refine ⟨s.rewind n r, (n+1:ℝ)-(2+r), ⟨?_,?_,?_⟩,by linarith [hr.2],?_⟩
  · intro x hx
    exact pull_regular hl (Regular.shift (s.chain_reg hl
      (show 0 < x+(2+r) by linarith [hr.1]))) (hv x hx)
  · intro x hx
    have h₀ : 0 < x+(2+r) := by linarith [hr.1]
    rw [rewind,rewind,add_right_comm,s.chain_step h₀.le,Function.iterate_succ_apply,
      pull_push hl,Function.iterate_succ_apply',push_pull hl (pull_pos hl (hv x hx))]
  · rw [rewind,show (-1:ℝ)+(2+r)=r+1 by ring,s.chain_step hr.1.le,
      Function.iterate_succ_apply,pull_push hl]
    exact pull_knot hl he
  · intro x hx
    rw [s.rewind_same hl n r hx.1,s.chain_base hx]

end Seed

end TetrationEnergy.Single.Above

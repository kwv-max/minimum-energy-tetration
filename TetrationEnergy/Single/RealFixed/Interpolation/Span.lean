import TetrationEnergy.Single.RealFixed.Interpolation.Expand

/-! Scaled lengths of consecutive integer steps and their remaining sum. -/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.RealFixed
open Real Set Filter Topology Welding Recover


variable {L x y : ℝ} (p : Param L)

def spanAt (L : ℝ) (n : ℕ) := L * (node L (n+1) - node L n)
def remaining (L μ : ℝ) (n : ℕ) := μ - L * node L n
def Param.logOdds (n : ℕ) (x : ℝ) := odds (node L n) (p.tower (n+x)) (node L (n+1))

theorem Param.sample (n : ℕ) : node L n = p.tower n := integer_node p.real_tower.1 n

theorem node_succ (L : ℝ) (n : ℕ) : node L (n+1) = step L (node L n) := by
  rw [node,Function.iterate_succ_apply']; rfl

include p in
theorem Param.node_strict (n : ℕ) : node L n < node L (n+1) := by
  rw [p.sample,p.sample,Nat.cast_add_one]
  exact sub_pos.mp (cell_pos p.real_tower.1 n)

include p in
theorem Param.span_pos (n : ℕ) : 0 < spanAt L n := mul_pos p.Lpos (sub_pos.mpr (p.node_strict n))

include p in
theorem Param.span_anti : Antitone (spanAt L) := by
  apply antitone_nat_of_succ_le
  intro n
  have hu : node L (n+1) ≤ exp p.t := by rw [p.sample]; exact (p.node_bounds _).2.le
  have hl := p.step_lip (x:=node L n) hu
  rw [← node_succ,← node_succ,abs_of_pos (sub_pos.mpr (p.node_strict n))] at hl
  exact mul_le_mul_of_nonneg_left hl p.Lpos.le

theorem Param.gap_scale (n : ℕ) : remaining L p.t n = p.t*tipGap p n := by
  have hh : p.t / exp p.t = L := (div_eq_iff (exp_pos _).ne').mpr p.fixed.symm
  rw [remaining,p.sample,tipGap,mul_div_left_comm,hh]
  linarith only [p.fixed]

theorem Param.rem_pos (n : ℕ) : 0 < remaining L p.t n := by
  rw [p.gap_scale]
  exact mul_pos p.pos (p.gap_pos n)

theorem remaining_step (L μ : ℝ) (n : ℕ) :
    remaining L μ n = spanAt L n + remaining L μ (n+1) := by
  unfold remaining spanAt
  ring

theorem Param.offset_mem (hx : x ∈ Ioo (0:ℝ) 1) (n : ℕ) :
    p.tower (n+x) ∈ Ioo (node L n) (node L (n+1)) := by
  rw [p.sample,p.sample,Nat.cast_add_one]
  have hn := Nat.cast_nonneg (α:=ℝ) n
  have h := (by linarith [hx.1] : -2 < n+x)
  exact ⟨p.real_tower.1.strict (show -2 < (n:ℝ) by linarith) h (by linarith [hx.1]),
    p.real_tower.1.strict h (show -2 < (n:ℝ)+1 by linarith) (by linarith [hx.2])⟩

theorem Param.translate (hx : x ∈ Ioo (0:ℝ) 1) (n : ℕ) :
    p.tower ((n+1:ℕ)+x) = step L (p.tower (n+x)) := by
  have hn := Nat.cast_nonneg (α:=ℝ) n
  rw [Nat.cast_add_one,add_right_comm]
  exact p.real_tower.1.step _ (by linarith [hx.1])

theorem Param.odds_order (hx : x ∈ Ioo (0:ℝ) 1) (hy : y ∈ Ioo (0:ℝ) 1)
    (h : x ≤ y) (n : ℕ) :
    4*(p.tower y-p.tower x) ≤ (node L 1-node L 0)*(p.logOdds n y-p.logOdds n x) := by
  induction n with
  | zero =>
    simpa [Param.logOdds] using odds_lipschitz (p.offset_mem hx 0) (p.offset_mem hy 0)
      (p.real_tower.1.strict.monotoneOn (show -2 < (0:ℕ)+x by simp; linarith [hx.1])
        (show -2 < (0:ℕ)+y by simp; linarith [hy.1]) (by simpa using h))
  | succ n ih =>
    have hn := Nat.cast_nonneg (α:=ℝ) n
    have hh : p.tower (n+x) ≤ p.tower (n+y) := p.real_tower.1.strict.monotoneOn
      (show -2 < n+x by linarith [hx.1]) (show -2 < n+y by linarith [hy.1]) (by linarith)
    refine ih.trans (mul_le_mul_of_nonneg_left ?_ (sub_pos.mpr (p.node_strict 0)).le)
    have he := odds_expands p.Lpos (p.offset_mem hx n) (p.offset_mem hy n) hh
    simpa only [Param.logOdds,p.translate hx,p.translate hy,← node_succ] using he

end TetrationEnergy.Single.RealFixed

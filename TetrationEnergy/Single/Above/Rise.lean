import TetrationEnergy.Single.Above.Chain

/-! Translate a forward orbit so that a finite number of logarithms normalizes it at zero. -/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Above
open Real Set Filter Topology


variable {x y L : ℝ}

def knot (L : ℝ) (n : ℕ) := (fun t : ℝ => exp (L*t))^[n] 0

@[simp] theorem knot_zero (L : ℝ) : knot L 0 = 0 := rfl

theorem knot_step (L : ℝ) (n : ℕ) : knot L (n+1) = exp (L*knot L n) :=
  Function.iterate_succ_apply' _ _ _

theorem knot_large (hl : 0 < L) (hb : -1 < log L) (y : ℝ) : ∃ n, y < knot L n := by
  have hu : 0 < log L+1 := by linarith
  obtain ⟨n,hn⟩ := exists_nat_gt (L*y/(log L+1))
  have hh (m : ℕ) : (m:ℝ)*(log L+1) ≤ L*knot L m := by
    induction m with
    | zero => simp
    | succ m ih =>
      have h := add_one_le_exp (log L+L*knot L m)
      rw [Real.exp_add,Real.exp_log hl] at h
      rw [Nat.cast_succ,knot_step]
      linarith only [ih,h]
  exact ⟨n,lt_of_mul_lt_mul_left (((div_lt_iff₀ hu).mp hn).trans_le (hh n)) hl.le⟩

namespace Seed
variable (s : Seed L)

theorem chain_cont (hl : 0 < L) : ContinuousOn (fun t => (s.chain t).val) (Ici 0) := by
  intro t ht
  rcases (show 0 ≤ t from ht).eq_or_lt with h|h
  · subst t
    have he : (fun z => (s.chain z).val) =ᶠ[𝓝 0] (fun z => (s.w z).val) := by
      filter_upwards [gt_mem_nhds zero_lt_one] with z hz
      simp [chain,Nat.floor_eq_zero.mpr hz]
    exact ((s.reg 0 (by norm_num)).value.congr_of_eventuallyEq he).continuousAt.continuousWithinAt
  · exact (s.chain_reg hl h).value.continuousAt.continuousWithinAt

theorem chain_strict (hl : 0 < L) :
    StrictMonoOn (fun t => (s.chain t).val) (Ici 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Ici _) (s.chain_cont hl)
  intro x hx
  rw [interior_Ici] at hx
  rw [(s.chain_reg hl hx).value.deriv]
  exact (s.chain_reg hl hx).pos

theorem above_knot (hl : 0 < L) (n : ℕ) :
    knot L n < (s.chain ((n:ℝ)+1)).val := by
  induction n with
  | zero =>
    rw [Nat.cast_zero,zero_add,knot_zero,s.chain_base (by norm_num),s.glue]
    exact exp_pos _
  | succ n ih =>
    rw [Nat.cast_succ,s.chain_step (by positivity),knot_step]
    exact exp_lt_exp.mpr (mul_lt_mul_of_pos_left ih hl)

theorem normalizer (hl : 0 < L) (hb : -1 < log L) :
    ∃ (n : ℕ) (r : ℝ), r ∈ Ioo (0:ℝ) (n+1) ∧ (s.chain r).val = knot L n := by
  obtain ⟨n,hn⟩ := knot_large hl hb (s.chain 0).val
  have hu := s.above_knot hl n
  obtain ⟨r,hr,he⟩ := intermediate_value_Icc (by positivity : (0:ℝ) ≤ n+1)
    ((s.chain_cont hl).mono Icc_subset_Ici_self) (show knot L n ∈ Icc _ _ from ⟨hn.le,hu.le⟩)
  exact ⟨n,r,⟨hr.1.lt_of_ne (by rintro rfl; exact hn.ne he),
    hr.2.lt_of_ne (by rintro rfl; exact hu.ne he.symm)⟩,he⟩

end Seed

end TetrationEnergy.Single.Above

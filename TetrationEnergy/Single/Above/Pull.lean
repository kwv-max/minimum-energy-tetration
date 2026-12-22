import TetrationEnergy.Single.Above.Rise

/-! Logarithmic pullback on its actual domain, including the last positive input. -/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Above
open Real Set Filter Topology


variable {L x : ℝ} {W : ℝ → Data} {j : Data}

theorem pull_many (hl : 0 < L) (n : ℕ) (j : Data) :
    (pull L)^[n] ((push L)^[n] j) = j := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply' (push L),Function.iterate_succ_apply (pull L),
      pull_push hl,ih]

theorem pull_knot (hl : 0 < L) {n : ℕ} (hj : j.val = knot L n) :
    ((pull L)^[n] j).val = 0 := by
  induction n generalizing j with
  | zero => exact hj
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    apply ih
    simp only [pull,hj,knot_step,log_exp,mul_div_cancel_left₀ _ hl.ne']

theorem pull_pos (hl : 0 < L) {n : ℕ} (hj : knot L n < j.val) :
    0 < ((pull L)^[n] j).val := by
  induction n generalizing j with
  | zero => exact hj
  | succ n ih =>
    rw [knot_step] at hj
    rw [Function.iterate_succ_apply]
    apply ih
    rw [pull,lt_div_iff₀ hl,mul_comm]
    exact (log_exp (L*knot L n)).symm.trans_lt (log_lt_log (exp_pos _) hj)

theorem pull_regular (hl : 0 < L) {n : ℕ} (hw : Regular W x)
    (he : knot L n < (W x).val) :
    Regular (fun t => (pull L)^[n+1] (W t)) x := by
  induction n generalizing W with
  | zero => exact hw.prev hl he
  | succ n ih =>
    rw [knot_step] at he
    have hh := hw.prev hl ((exp_pos _).trans he)
    simp only [Function.iterate_succ_apply (pull L) (n+1)]
    apply ih hh
    rw [pull,lt_div_iff₀ hl,mul_comm]
    exact (log_exp (L*knot L n)).symm.trans_lt (log_lt_log (exp_pos _) he)

namespace Seed
variable (s : Seed L)

theorem chain_iter (hx : 0 ≤ x) (m : ℕ) :
    s.chain (x+m) = (push L)^[m] (s.chain x) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.cast_succ,← add_assoc,s.chain_step (by positivity),ih,Function.iterate_succ_apply']

def rewind (n : ℕ) (r h : ℝ) : Data := (pull L)^[n+1] (s.chain (h+(2+r)))

theorem rewind_same (hl : 0 < L) (n : ℕ) (r : ℝ) (hx : 0 ≤ x) :
    s.rewind n r ((n+1:ℝ)-(2+r)+x) = s.chain x := by
  rw [rewind,show (n+1:ℝ)-(2+r)+x+(2+r) = x+((n+1:ℕ):ℝ) by
    rw [Nat.cast_succ]; ring,s.chain_iter hx,pull_many hl]

end Seed

end TetrationEnergy.Single.Above

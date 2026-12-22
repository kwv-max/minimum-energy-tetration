import TetrationEnergy.Single.RealFixed.Uniform.Conclusion
import Mathlib.Analysis.Convex.Deriv

/-! Interpolation on one height interval, including the double fixed point. -/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.RealFixed
open Real Set Filter Topology Welding Recover


variable {L x y : ℝ} (p : Param L)

/-- The fraction of one unit step covered after an offset x in the limiting scale. -/
def piece (μ x : ℝ) : ℝ :=
  if μ = 1 then x else (1 - exp (log μ * x))/(1-μ)

def pieceSlope (μ : ℝ) : ℝ := if μ = 1 then 1 else -log μ / (1-μ)

theorem Param.pieceSlope_pos : 0 < pieceSlope p.t := by
  unfold pieceSlope
  split
  · exact zero_lt_one
  · rename_i hn
    have h := p.small.lt_of_ne hn
    exact div_pos (neg_pos.mpr (Real.log_neg p.pos h)) (sub_pos.mpr h)

theorem Param.piece_deriv (x : ℝ) : HasDerivAt (piece p.t)
    (pieceSlope p.t * exp (log p.t * x)) x := by
  by_cases h : p.t = 1
  · rw [show piece p.t = fun x => x by ext y; simp [piece,h]]
    simpa [pieceSlope,h] using hasDerivAt_id' x
  have hd := (((hasDerivAt_id' x).const_mul (log p.t)).exp.const_sub 1).div_const (1-p.t)
  rw [show piece p.t = fun x => (1-exp (log p.t*x))/(1-p.t) by ext y; simp [piece,h]]
  rw [show pieceSlope p.t * exp (log p.t * x) =
      -(exp (log p.t * x) * (log p.t * 1)) / (1-p.t) by
    simp only [pieceSlope,if_neg h]; ring]
  exact hd

theorem Param.piece_strict : StrictMono (piece p.t) := by
  apply strictMono_of_deriv_pos
  intro x
  rw [(p.piece_deriv x).deriv]
  exact mul_pos p.pieceSlope_pos (exp_pos _)

@[simp] theorem piece_zero (μ : ℝ) : piece μ 0 = 0 := by simp [piece]

theorem Param.piece_one : piece p.t 1 = 1 := by
  by_cases h : p.t = 1
  · simp [piece,h]
  simp [piece,h,exp_log p.pos,sub_ne_zero.mpr (Ne.symm h)]

theorem Param.piece_mem (hx : x ∈ Ioo (0:ℝ) 1) : piece p.t x ∈ Ioo (0:ℝ) 1 :=
  ⟨(piece_zero p.t).symm.trans_lt (p.piece_strict hx.1),
    (p.piece_strict hx.2).trans_eq p.piece_one⟩

theorem Param.piece_balance (x : ℝ) :
    (1 - piece p.t (1-x) + p.t * piece p.t (1-x)) * piece p.t x =
      1 - piece p.t (1-x) := by
  by_cases h : p.t = 1
  · simp [piece,h]
  have hd : exp (log p.t * (1-x)) * exp (log p.t * x) = p.t := by
    rw [← exp_add,show log p.t * (1-x) + log p.t * x = log p.t by ring,exp_log p.pos]
  have hn := sub_ne_zero.mpr (Ne.symm h)
  simp only [piece,if_neg h]
  field_simp
  linear_combination (p.t-1) * hd

/-- An eventual lower bound on one-step chords. No differentiability is assumed. -/
def LowerChords (μ : ℝ) (T : ℝ → ℝ) : Prop :=
  ∀ᶠ h : ℝ in atTop, ∀ x ∈ Ioo (0:ℝ) 1,
    piece μ x * (T (h+1) - T h) ≤ T (h+x) - T h

end TetrationEnergy.Single.RealFixed

import TetrationEnergy.Single.Slit.IterateBound
import TetrationEnergy.Single.Slit.Represent
import TetrationEnergy.Single.Kneser.KneserEndLog

/-!
# Amplification of the error at a representative

For bounded real height, the absolute value of the integer shift grows
at most logarithmically in the inverse distance to the upper fixed point.
The exponential cost of iteration therefore leaves a square-root bound.
-/

set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Slit
open Set Filter Topology Fixed Orbit

variable {L B C : ℝ} {A : ℂ → ℂ} {z x : ℂ} {n : ℤ}

theorem Represents.level_bound (hr : Represents L A z x n) :
    |(n:ℝ)| ≤ |z.re| + ‖A x‖ := by
  have he : z.re = (A x).re + n := congrArg Complex.re hr.2
  rw [show (n:ℝ) = z.re + -(A x).re by linarith]
  apply (abs_add_le _ _).trans
  rw [abs_neg]
  exact add_le_add le_rfl (Complex.abs_re_le_norm _)

theorem Represents.amplification_bound (hr : Represents L A z x n)
    (hx : x ∈ fundamental L) (hz : |z.re| ≤ B)
    (ha : ‖A x‖ ≤ C - Real.log ‖x-P L‖) :
    Real.exp (|(n:ℝ)|/2) * ‖x-P L‖ ≤ Real.exp ((B+C)/2) * Real.sqrt ‖x-P L‖ := by
  have hp := norm_pos_iff.mpr (sub_ne_zero.mpr hx.2.2.1)
  rw [← Real.log_le_log_iff (by positivity) (by positivity),Real.log_mul
    (by positivity) hp.ne',Real.log_mul (by positivity) (by positivity),
    Real.log_exp,Real.log_exp,Real.log_sqrt hp.le]
  linarith only [ha,hz,hr.level_bound]

theorem tower_bound_at_upper (q : IsKneserAbel L A) (h : Certificate L) (B : ℝ) :
    ∃ C > (0:ℝ), ∀ᶠ x in 𝓝[fundamental L] (P L), ∀ (z : ℂ) (n : ℤ),
      Represents L A z x n → |z.re| ≤ B →
      ‖tower L A z - P L‖ ≤ C * Real.sqrt ‖x-P L‖ := by
  obtain ⟨C,hC⟩ := q.log_bound_upper h
  obtain ⟨r,hr,hb⟩ := iterate_bound h
  let K := Real.exp ((B+C)/2)
  have ht : Tendsto (fun x : ℂ => K * Real.sqrt ‖x-P L‖) (𝓝[fundamental L] (P L)) (𝓝 0) := by
    have hd : Continuous (fun x : ℂ => K * Real.sqrt ‖x-P L‖) := by fun_prop
    simpa using (hd.continuousWithinAt (s := fundamental L) (x := P L)).tendsto
  refine ⟨K,Real.exp_pos _,?_⟩
  filter_upwards [self_mem_nhdsWithin,hC,ht.eventually (gt_mem_nhds hr)] with x hx ha hk z n hz hB
  have hu := hz.amplification_bound hx hB ha
  rw [hz.value q]
  exact (hb _ _ (hu.trans_lt hk)).trans hu

end TetrationEnergy.Single.Slit

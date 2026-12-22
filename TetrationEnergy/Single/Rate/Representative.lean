import TetrationEnergy.Single.Height.RecoverCongr
import TetrationEnergy.Single.Rate.HeightRate

/-!
# Recovery and derivative rates for arbitrary minimizing representatives

The integral uses only the restriction to [0,1], and the inverse selects
from a predicate on that interval. Therefore the entire chosen inverse is
unchanged by values of the speed outside [0,1]. This gives equality of the
extensions and of all their ambient derivatives, including the seams.
-/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Rate
open Set Filter Topology Welding

variable {L : ℝ} {f g : ℝ → ℝ}

theorem SmoothRate.within_congr {s : ℝ} {v t : ℕ → ℝ → ℝ} {w u : ℝ → ℝ} {K : Set ℝ}
    (h : SmoothRate s v w K) (hK : UniqueDiffOn ℝ K) (he : EqOn w u K)
    (he' : ∀ᶠ n in atTop, EqOn (v n) (t n) K) (j : ℕ) :
    UniformRate s (fun n => iteratedDerivWithin j (t n) K) (iteratedDerivWithin j u K) K := by
  apply (h.2 j).congr
  · intro x hx
    exact (iteratedDerivWithin_eq_iteratedDeriv hK (h.1.1 x hx).contDiffAt hx).symm.trans
      (iteratedDerivWithin_congr he hx)
  filter_upwards [he',h.1.2.1] with n hn ha x hx
  exact (iteratedDerivWithin_eq_iteratedDeriv hK (ha x hx).contDiffAt hx).symm.trans
    (iteratedDerivWithin_congr hn hx)

variable {F : ℕ → ℝ → ℝ} (hl : L = Real.log 2 ∨ L = 1)
  (hf : ∀ᶠ n in atTop, MinimizingFunction n L (F n))
include hl hf

theorem representative_eqOn : ∀ᶠ n in atTop, EqOn (F n) (minimumSequence L n) (Icc 0 1) :=
  hf.mono fun _ hn => (minimizingFunction_iff_minimumSequence (certificate_of_base hl).root.Lpos).mp hn

theorem representative_inverse_eq : ∀ᶠ n in atTop,
    recoveredInverse (F n) = recoveredInverse (minimumSequence L n) :=
  (representative_eqOn hl hf).mono fun _ hn => recoveredInverse_eq hn

theorem representative_height_solution : ∀ᶠ n in atTop,
    HeightSolution L (heightExtension L (recoveredInverse (F n))) := by
  filter_upwards [representative_inverse_eq hl hf,minimum_height_solution hl] with n he hn
  rwa [he]

theorem representative_height_contDiff : ∀ᶠ n in atTop,
    ContDiffOn ℝ (n+1:ℕ) (heightExtension L (recoveredInverse (F n))) (Ioi (-2)) := by
  filter_upwards [representative_inverse_eq hl hf,minimum_height_contDiff hl] with n he hn
  rwa [he]

theorem representative_height_rate (j : ℕ) {K : Set ℝ} (hK : IsCompact K) (hs : K ⊆ Ioi (-2)) :
    UniformRate (exponent L) (fun n => iteratedDeriv j
        (heightExtension L (recoveredInverse (F n))))
      (iteratedDeriv j (heightExtension L (kneserInverse L))) K := by
  apply (height_rate hl j hK hs).congr (fun _ _ => rfl)
  filter_upwards [representative_inverse_eq hl hf] with n he
  rw [he]
  exact (fun _ _ => rfl)

theorem representative_speed_rate (j : ℕ) :
    UniformRate (exponent L) (fun n => iteratedDerivWithin j (F n) (Icc 0 1))
      (iteratedDerivWithin j (kneserSpeed L) (Icc 0 1)) (Icc 0 1) :=
  (smooth_minimum hl).within_congr (uniqueDiffOn_Icc zero_lt_one) (fun _ _ => rfl)
    ((representative_eqOn hl hf).mono fun _ hn => hn.symm) j

theorem representative_abel_rate (j : ℕ) :
    UniformRate (exponent L) (fun n => iteratedDerivWithin j (recoveredAbel (F n)) (Icc 0 1))
      (iteratedDerivWithin j (kneser L) (Icc 0 1)) (Icc 0 1) :=
  (smooth_abel hl).within_congr (uniqueDiffOn_Icc zero_lt_one) (fun _ _ => rfl)
    ((representative_eqOn hl hf).mono fun _ hn => recoveredAbel_congr hn.symm) j

theorem representative_inverse_rate (j : ℕ) :
    UniformRate (exponent L) (fun n => iteratedDerivWithin j (recoveredInverse (F n)) (Icc (-1) 0))
      (iteratedDerivWithin j (kneserInverse L) (Icc (-1) 0)) (Icc (-1) 0) := by
  obtain ⟨_,_,hv,hb⟩ := minimum_speed_bounds hl
  apply (smooth_inverse hl).within_congr (uniqueDiffOn_Icc (by norm_num : (-1:ℝ) < 0))
    ((flowSeed_spec hv (kneser_speed_analytic hl)).same.trans (kneser_inverse_recovered hl)) _ j
  filter_upwards [hb,(minimum_smooth hl).2.1,representative_inverse_eq hl hf] with n hn ha he
  rw [he]
  exact (flowSeed_spec hn ha).same

end TetrationEnergy.Single.Rate

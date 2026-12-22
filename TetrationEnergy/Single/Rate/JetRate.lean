import TetrationEnergy.Single.Rate.NoEscape
import TetrationEnergy.Single.Rate.Estimates.DensityRate
import TetrationEnergy.Single.Rate.Estimates.Transfer
import TetrationEnergy.Single.KneserLimit

/-!
# Rate in the original variational problem, indexed by n = k−1

The exponent is an upper bound on the error. No matching lower bound is
claimed. All derivatives are taken on the closed interval.
-/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Rate
open Set Filter Topology Real
open Complex (I)
open scoped ComplexConjugate

variable {L κ T d u δ ν M : ℝ} {X U W S H F : ℂ → ℂ} {D : ℝ → ℝ}


def exponent (L : ℝ) := 2 * (Fixed.ν L - 1)

theorem exponent_gt_six (hl : L = Real.log 2 ∨ L = 1) : 6 < exponent L := by
  unfold exponent
  linarith [(certificate_of_base hl).nu]

theorem atlas_rate (h : Atlas L κ T d u δ X U W D) (hL : 0 < L)
    (q : Parameters d u δ ν) (f : ℕ → ℝ → ℝ)
    (hf : ∀ n, AdmissibleFunction n L (f n)) (hM : 0 ≤ M)
    (hb : ∀ᶠ n in atTop, ∀ g, AdmissibleFunction n L g →
      derivativeEnergy n (f n) ≤ M^2 * derivativeEnergy n g) (j : ℕ) :
    ∃ C > (0:ℝ), ∀ᶠ n in atTop, ∀ x ∈ Icc (0:ℝ) 1,
      |iteratedDerivWithin j (f n) (Icc 0 1) x -
       iteratedDerivWithin j (fun t => D 0 / D t) (Icc 0 1) x| ≤ C * decay (2*(ν-1)) n := by
  obtain ⟨H,S,hs,hr,he⟩ := profile_exists h hL q
  exact jet_bound_of_density_rate h hL hs hr hM (profile_control h hL q hs he hM)
    (improved_bound h hL q hs) f hf hb j

theorem near_rate (hl : L = Real.log 2 ∨ L = 1)
    (f : ℕ → ℝ → ℝ) (hf : ∀ n, AdmissibleFunction n L (f n)) (hM : 0 ≤ M)
    (hb : ∀ᶠ n in atTop, ∀ g, AdmissibleFunction n L g →
      derivativeEnergy n (f n) ≤ M^2 * derivativeEnergy n g) (j : ℕ) :
    ∃ C > (0:ℝ), ∀ᶠ n in atTop, ∀ x ∈ Icc (0:ℝ) 1,
      |iteratedDerivWithin j (f n) (Icc 0 1) x -
       iteratedDerivWithin j (kneserSpeed L) (Icc 0 1) x| ≤ C * decay (exponent L) n := by
  obtain ⟨κ,T,X,U,W,h⟩ := (kneser_spec hl).atlas hl
  have hc := certificate_of_base hl
  exact atlas_rate h hc.root.Lpos (Parameters.certified hc) f hf hM hb j

theorem minimum_rate (hl : L = Real.log 2 ∨ L = 1) (j : ℕ) :
    ∃ C > (0:ℝ), ∀ᶠ n in atTop, ∀ x ∈ Icc (0:ℝ) 1,
      |iteratedDerivWithin j (minimumSequence L n) (Icc 0 1) x -
       iteratedDerivWithin j (kneserSpeed L) (Icc 0 1) x| ≤ C * decay (exponent L) n := by
  have hm := minimumSequence_minimizes (certificate_of_base hl).root.Lpos
  exact near_rate hl _ (fun n => (hm n).1) zero_le_one
    (Eventually.of_forall fun n => by simpa using (hm n).2) j

end TetrationEnergy.Single.Rate

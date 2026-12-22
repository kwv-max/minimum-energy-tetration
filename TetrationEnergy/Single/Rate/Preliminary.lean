import TetrationEnergy.Single.Rate.Estimates.DensityRate
import TetrationEnergy.Single.Rate.Estimates.Transfer
import TetrationEnergy.Single.KneserLimit

/-! The preliminary little-o estimate, independent of the later
rescaling and tilted mean argument. -/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Rate
open Set Filter Topology Real
open Complex (I)
open scoped ComplexConjugate

variable {L κ T d u δ ν M : ℝ} {X U W S H F : ℂ → ℂ} {D : ℝ → ℝ}


theorem preliminary_near (hl : L = Real.log 2 ∨ L = 1)
    (f : ℕ → ℝ → ℝ) (hf : ∀ n, AdmissibleFunction n L (f n)) (hM : 0 ≤ M)
    (hb : ∀ᶠ n in atTop, ∀ g, AdmissibleFunction n L g →
      derivativeEnergy n (f n) ≤ M^2 * derivativeEnergy n g) (j : ℕ) :
    TendstoUniformlyOn (fun (n : ℕ) x => ((n:ℝ)+1)^(Fixed.ν L) *
      (iteratedDerivWithin j (f n) (Icc 0 1) x -
        iteratedDerivWithin j (kneserSpeed L) (Icc 0 1) x)) 0 atTop (Icc 0 1) := by
  obtain ⟨κ,T,X,U,W,h⟩ := (kneser_spec hl).atlas hl
  have hc := certificate_of_base hl
  have q := Parameters.certified hc
  obtain ⟨H,S,hs,hr,he⟩ := profile_exists h hc.root.Lpos q
  exact jet_vanish_of_density_rate h hc.root.Lpos hs hr hM
    (profile_control h hc.root.Lpos q hs he hM) f hf hb j

end TetrationEnergy.Single.Rate

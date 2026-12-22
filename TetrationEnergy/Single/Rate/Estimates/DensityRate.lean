import TetrationEnergy.Single.Rate.Profile
import TetrationEnergy.Single.Rate.Reference.Collar
import TetrationEnergy.Single.Rate.Fourier.Moments
import TetrationEnergy.Single.Rate.Estimates.Leading
import TetrationEnergy.Single.Rate.Estimates.Stability
import TetrationEnergy.Single.Rate.Fourier.Pair

/-! The positive-mode estimate and stability inequality close the
leading-coefficient bound by first testing the zero-tail competitor. -/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Rate
open Set Filter Topology Real
open Complex (I)
open scoped ComplexConjugate

variable {L κ T d u δ ν M : ℝ} {X U W S H F : ℂ → ℂ} {D : ℝ → ℝ}


theorem profile_moments (h : Atlas L κ T d u δ X U W D) (q : Parameters d u δ ν)
    (hs : Profile L T d X H S) (he : EndExpansion T ν S) :
    SmallMoments T d ν S := by
  have hn : 2 < ν := by linarith [q.exponent]
  exact smallMoments h.inside.angle q.lower h.inside.exponent hn hs.control
    (collarData h.inside.angle hn hs.analytic hs.symmetry he)

theorem profile_stability (h : Atlas L κ T d u δ X U W D) (hL : 0 < L)
    (q : Parameters d u δ ν) (hs : Profile L T d X H S) (hm : SmallMoments T d ν S) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ n : ℕ in atTop, ∀ v : Data n, v.Glued L →
      gauge L T X S n v ≤ K * budget κ ν v :=
  stable h hL q.horizontal q.vertical hs (by linarith [q.exponent])
    (angular_bound hL (zero_lt_one.trans h.radius) h.inside h.outside h.contour hs hm
      (by linarith [q.exponent]))

theorem profile_control (h : Atlas L κ T d u δ X U W D) (hL : 0 < L)
    (q : Parameters d u δ ν) (hs : Profile L T d X H S) (he : EndExpansion T ν S)
    (hM : 0 ≤ M) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ v : Data n, v.Glued L →
      ‖v.density‖ ≤ M * |lead n L| → gauge L T X S n v ≤ C * decay ν n ∧
        κ^(n+1) * ‖v.tail‖ ≤ C * decay ν n := by
  have hm := profile_moments h q hs he
  exact density_rate h hL hs (by linarith [q.exponent]) hm (profile_stability h hL q hs hm) hM

theorem coefficient_bound (h : Atlas L κ T d u δ X U W D) (hL : 0 < L)
    (q : Parameters d u δ ν) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, κ^n * |lead n L| ≤ C * decay ν n := by
  obtain ⟨H,S,hs,_,he⟩ := profile_exists h hL q
  have hm := profile_moments h q hs he
  exact leading_rate h hL hs (by linarith [q.exponent]) hm (profile_stability h hL q hs hm)

end TetrationEnergy.Single.Rate

import TetrationEnergy.Single.Height.HeightsSolution
import TetrationEnergy.Single.Height.HeightsUniform

/-! # Convergence on the full real height domain

For the two bases L = log 2 and L = 1 the extended inverses are eventually
normalized, continuous, strictly increasing solutions on (−2,∞), converging
uniformly on every compact subset to the extended real Kneser inverse. -/

set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single
open Set Filter Topology Welding

variable {L M : ℝ} {α : ℝ → ℝ}

namespace IsKneserReal

variable (q : IsKneserReal L α) (hl : L = Real.log 2 ∨ L = 1)
include q hl

theorem height_seed : HeightSeed (Function.invFunOn α (Icc 0 1)) := by
  obtain ⟨_,_,hv⟩ := q.speed_bounds hl
  exact (HeightSeed.of_speed hv).congr (q.recovered_inverse_eq hl)

/-- Only eventual continuity and uniform convergence to the speed on the
unit segment are needed for convergence of recovered heights. -/
theorem heights {ι : Type*} {p : Filter ι} [NeBot p] {F : ι → ℝ → ℝ}
    (hc : ∀ᶠ i in p, ContinuousOn (F i) (Icc 0 1))
    (ht : TendstoUniformlyOn F (fun x => deriv α 0 / deriv α x) p (Icc 0 1)) :
    (∀ᶠ i in p, HeightSolution L (heightExtension L (recoveredInverse (F i)))) ∧
    TendstoLocallyUniformlyOn (fun i => heightExtension L (recoveredInverse (F i)))
      (heightExtension L (Function.invFunOn α (Icc 0 1))) p (Ioi (-2)) := by
  obtain ⟨_,_,_,he⟩ := Recover.common_bounds hc ht (q.speed_pos hl)
  have h := q.height_seed hl
  exact ⟨he.mono fun _ h => (HeightSeed.of_speed h).solution (certificate_of_base hl).root.Lpos,
    heightExtension_locallyUniform L h.cont h.pos (q.recover hl hc ht).2⟩

theorem near_heights (f : ℕ → ℝ → ℝ) (hf : ∀ n, AdmissibleFunction n L (f n))
    (hm : 0 ≤ M) (hb : ∀ᶠ n in atTop, ∀ g, AdmissibleFunction n L g →
      derivativeEnergy n (f n) ≤ M^2 * derivativeEnergy n g) :
    (∀ᶠ n in atTop, HeightSolution L (heightExtension L (recoveredInverse (f n)))) ∧
    TendstoLocallyUniformlyOn (fun n => heightExtension L (recoveredInverse (f n)))
      (heightExtension L (Function.invFunOn α (Icc 0 1))) atTop (Ioi (-2)) := by
  apply q.heights hl (Eventually.of_forall fun n => (hf n).2.1)
  simpa only [iteratedDerivWithin_zero] using q.near_jets hl f hf hm hb 0

end IsKneserReal

variable (hl : L = Real.log 2 ∨ L = 1)
include hl

theorem kneser_height_seed : HeightSeed (kneserInverse L) :=
  (kneser_spec hl).height_seed hl

theorem kneser_height_solution : HeightSolution L (heightExtension L (kneserInverse L)) :=
  (kneser_height_seed hl).solution (certificate_of_base hl).root.Lpos

theorem kneser_height_unique {T : ℝ → ℝ} (hb : EqOn T (kneserInverse L) (Icc (-1) 0))
    (hs : ∀ x : ℝ, -2 < x → T (x+1) = Real.exp (L * T x)) :
    EqOn T (heightExtension L (kneserInverse L)) (Ioi (-2)) :=
  heightExtension_unique (certificate_of_base hl).root.Lpos hb hs

theorem minimum_height_seed :
    ∀ᶠ n in atTop, HeightSeed (recoveredInverse (minimumSequence L n)) := by
  obtain ⟨_,_,_,he⟩ := minimum_speed_bounds hl
  exact he.mono fun _ hv => HeightSeed.of_speed hv

theorem minimum_height_solution : ∀ᶠ n in atTop,
    HeightSolution L (heightExtension L (recoveredInverse (minimumSequence L n))) :=
  (minimum_height_seed hl).mono fun _ h => h.solution (certificate_of_base hl).root.Lpos

theorem minimum_height_uniform {K : Set ℝ} (hK : IsCompact K) (hs : K ⊆ Ioi (-2)) :
    TendstoUniformlyOn (fun n => heightExtension L (recoveredInverse (minimumSequence L n)))
      (heightExtension L (kneserInverse L)) atTop K :=
  heightExtension_uniform L (kneser_height_seed hl).cont (kneser_height_seed hl).pos
    (minimum_inverse_uniform hl) hK hs

theorem minimum_height_locallyUniform :
    TendstoLocallyUniformlyOn (fun n => heightExtension L (recoveredInverse (minimumSequence L n)))
      (heightExtension L (kneserInverse L)) atTop (Ioi (-2)) :=
  heightExtension_locallyUniform L (kneser_height_seed hl).cont (kneser_height_seed hl).pos
    (minimum_inverse_uniform hl)

end TetrationEnergy.Single


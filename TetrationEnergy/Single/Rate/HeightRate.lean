import TetrationEnergy.Single.Rate.Height.AbelRate
import TetrationEnergy.Single.Rate.Height.HeightCells

/-! Same order of decay of every fixed derivative after extension
across all integer seams on any compact subset of (−2,∞). -/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Rate
open Set Filter Topology Real
open Complex (I)
open scoped ComplexConjugate

variable {L κ T d u δ ν M : ℝ} {X U W S H F : ℂ → ℂ} {D : ℝ → ℝ}

open Welding

theorem height_rate (hl : L = Real.log 2 ∨ L = 1) (j : ℕ) {K : Set ℝ}
    (hK : IsCompact K) (hs : K ⊆ Ioi (-2)) :
    UniformRate (exponent L) (fun n => iteratedDeriv j
        (heightExtension L (recoveredInverse (minimumSequence L n))))
      (iteratedDeriv j (heightExtension L (kneserInverse L))) K := by
  have hL := (certificate_of_base hl).root.Lpos
  obtain ⟨_,_,hv⟩ := (kneser_spec hl).speed_bounds hl
  have ha := kneser_speed_analytic hl
  have ht := flowSeed_spec hv ha
  have hu := ht.analytic_extension hv hL ha (kneser_speed_julia hl)
  have hb := minimum_flow_data hl
  have hj := height_jets_of_rate hL (ht.seed hv) (hb.mono fun _ hn => hn.1)
    ((smooth_inverse hl).allRates (by linarith [exponent_gt_six hl])) j (fun x hx => (hu x hx).contDiffAt)
      ((hb.and (eventually_ge_atTop j)).mono fun n hn x hx =>
        (hn.1.2.2 x hx).of_le (by exact_mod_cast hn.2.trans (Nat.le_succ n))) hK hs
  have hg {f g : ℝ → ℝ} (e : EqOn f g (Ioi (-2))) :
      EqOn (iteratedDeriv j f) (iteratedDeriv j g) K := by
    intro x hx
    have he : f =ᶠ[𝓝 x] g := (isOpen_Ioi.eventually_mem (hs hx)).mono fun _ hy => e hy
    exact he.iteratedDeriv_eq j
  exact hj.congr (hg (kneser_flow_same hl)) (hb.mono fun _ hn => hg hn.2.1)

end TetrationEnergy.Single.Rate

import TetrationEnergy.Single.Rate.Near.FiniteRecovery
import TetrationEnergy.Single.Height.PositiveTrial
import TetrationEnergy.Single.Rate.UniformNear
import TetrationEnergy.Single.Rate.Height.HeightCells
import TetrationEnergy.Single.FlowLimit

/-! Each Sobolev representative is extended with exactly its available
smoothness. The extensions disappear from the final error estimates. -/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Rate
open Set Filter Topology Welding
variable {L M : ℝ} {F v : ℕ → ℝ → ℝ}

def WithinFactor (L M : ℝ) (n : ℕ) (g : ℝ → ℝ) : Prop :=
  AdmissibleFunction n L g ∧
    derivativeEnergy n g ≤ M * derivativeEnergy n (minimumSequence L n)

variable (hl : L = Real.log 2 ∨ L = 1) (hM : 0 ≤ M)
  (hf : ∀ n, WithinFactor L M n (F n))
include hl hM hf

theorem extension_rates (hc : ∀ n : ℕ, ContDiff ℝ n (v n))
    (he : ∀ n, EqOn (F n) (v n) (Icc 0 1)) :
    AllRates (exponent L) v (kneserSpeed L) (Icc 0 1) := by
  have hs : 0 < exponent L := by linarith [exponent_gt_six hl]
  have ha := kneser_speed_analytic hl
  have hr (j : ℕ) : ∀ᶠ n in atTop, ∀ x ∈ Icc (0:ℝ) 1, ContDiffAt ℝ j (v n) x :=
    (eventually_ge_atTop j).mono fun n hn _ _ => (hc n).contDiffAt.of_le (by exact_mod_cast hn)
  intro j
  refine ⟨hs,ha,hr j,fun r _ => ?_⟩
  have hu : UniformRate (exponent L)
      (fun n => iteratedDerivWithin r (F n) (Icc 0 1))
      (iteratedDerivWithin r (kneserSpeed L) (Icc 0 1)) (Icc 0 1) := by
    obtain ⟨C,hC,h⟩ := uniform_near hl hM r
    exact ⟨C,hC,h.mono fun n hn => hn (F n) (hf n).1 (hf n).2⟩
  apply hu.congr (fun _ hx => iteratedDerivWithin_eq_iteratedDeriv
    (uniqueDiffOn_Icc zero_lt_one) (ha _ hx).contDiffAt hx)
  filter_upwards [hr r] with n hn x hx
  exact (iteratedDerivWithin_congr (he n) hx).trans
    (iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one) (hn x hx) hx)

theorem family_rates (j : ℕ) {K : Set ℝ} (hK : IsCompact K) (hsub : K ⊆ Ioi (-2)) :
    UniformRate (exponent L) (fun n => iteratedDerivWithin j (recoveredAbel (F n)) (Icc 0 1))
      (iteratedDerivWithin j (kneser L) (Icc 0 1)) (Icc 0 1) ∧
    UniformRate (exponent L) (fun n => iteratedDerivWithin j (recoveredInverse (F n)) (Icc (-1) 0))
      (iteratedDerivWithin j (kneserInverse L) (Icc (-1) 0)) (Icc (-1) 0) ∧
    UniformRate (exponent L) (fun n => iteratedDeriv j (recoveredTower L (F n)))
      (iteratedDeriv j (heightExtension L (kneserInverse L))) K := by
  have hL := (certificate_of_base hl).root.Lpos
  have hd (n : ℕ) := (hf n).1.1.contDiffOn (hf n).1.2.1
  choose v hc he using fun n => contDiff_extension_Icc zero_lt_one (hd n)
  have hv := extension_rates hl hM hf hc he
  have ht := (hv 0).uniform.tendsto (hv 0).pos
  obtain ⟨a,b,hw,hb⟩ := Recover.common_bounds (Eventually.of_forall
    fun n => (hc n).continuous.continuousOn) ht ((kneser_spec hl).speed_pos hl)
  have ha := kneser_speed_analytic hl
  have hA := hv.abel hw hb hc (Recover.abel_analytic hw ha)
    (fun _ hx => Recover.abel_deriv_germ hw ha hx)
  refine ⟨hA.within_congr (uniqueDiffOn_Icc zero_lt_one) (kneser_recovered hl)
    (Eventually.of_forall fun n => recoveredAbel_congr (he n).symm) j,?_⟩
  let t := fun n => finiteSeed n (v n)
  let u := flowSeed (kneserSpeed L)
  have hT : ∀ᶠ n in atTop, FiniteFlow n (v n) (t n) :=
    hb.mono fun n hn => finiteSeed_spec hn (hc n)
  have hu : InverseFlow (kneserSpeed L) u := flowSeed_spec hw ha
  have hi := hv.inverse hw hb hu.analytic hu.same
    (hT.mono fun _ hn => hn.same) (hT.mono fun _ hn => hn.regular) hu.ode
    (hT.mono fun _ hn => hn.ode)
  have hi' : ∀ᶠ n in atTop, EqOn (t n) (recoveredInverse (F n)) (Icc (-1) 0) :=
    hT.mono fun n hn => hn.same.trans (recoveredInverse_congr (he n).symm)
  refine ⟨hi.within_congr (uniqueDiffOn_Icc (by norm_num : (-1:ℝ) < 0))
    (hu.same.trans (kneser_inverse_recovered hl)) hi' j,?_⟩
  have hS : ∀ᶠ n in atTop, HeightSeed (t n) :=
    (hT.and hb).mono fun _ hn => hn.1.seed hn.2
  have hra : ∀ᶠ n in atTop, ∀ x ∈ Ioi (-2:ℝ), ContDiffAt ℝ j (heightExtension L (t n)) x := by
    filter_upwards [hT,hb,eventually_ge_atTop j] with n hn hb' hj x hx
    exact (hn.smooth hb' hL (hc n) (hf n).1 (he n) x hx).of_le
      (by exact_mod_cast hj.trans (Nat.le_succ n))
  have hU := hu.analytic_extension hw hL ha (kneser_speed_julia hl)
  have hh := height_jets_of_rate hL (hu.seed hw) hS hi j
    (fun _ hx => (hU _ hx).contDiffAt) hra hK hsub
  have hg {f g : ℝ → ℝ} (e : EqOn f g (Ioi (-2))) :
      EqOn (iteratedDeriv j f) (iteratedDeriv j g) K := by
    intro x hx
    have h : f =ᶠ[𝓝 x] g := (isOpen_Ioi.eventually_mem (hsub hx)).mono fun _ hy => e hy
    exact h.iteratedDeriv_eq j
  exact hh.congr (hg (kneser_flow_same hl))
    ((hS.and hi').mono fun _ hn => hg (heightExtension_congr hL hn.1 hn.2))

end TetrationEnergy.Single.Rate

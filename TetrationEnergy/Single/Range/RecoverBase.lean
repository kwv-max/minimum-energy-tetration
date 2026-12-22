import TetrationEnergy.Single.Range.Atlas
import TetrationEnergy.Single.General.Results
import TetrationEnergy.Single.Rate.Near.Family
import Mathlib.Analysis.Complex.RealDeriv

/-!
# Reconstruction and derivative rates for a certified base

The real inverse is identified on its own interval. Analyticity of the
tower on the slit plane then gives every real derivative of its extension.
-/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.RangeProof
open Set Filter Topology Welding Rate

/-- The charts with the derivative of the intrinsic real Abel coordinate. -/
def HasAtlas (L : ℝ) : Prop :=
  ∃ κ T X U W, Atlas L κ T (Fixed.β L).re (Fixed.u L) (Fixed.δ L)
    X U W (deriv (kneser L))

variable {L c a b x M : ℝ} {u : Weld.Cb} {F v : ℕ → ℝ → ℝ}

theorem hasAtlas (p : Weld.Outside L u c)
    (s : Orbit.Shape L (Weld.spanT L u c) (Band.extended L u c))
    (q : Weld.ContourResult L (Weld.spanT L u c) (Weld.kappa L u c) (Band.extended L u c))
    (he : Endpoints L (Weld.kappa L u c)) : HasAtlas L :=
  ⟨_,_,_,_,atlas p s q he⟩

variable (h : Fixed.Certificate L)
include h

theorem exponent_gt_six : 6 < exponent L := by
  unfold exponent
  linarith [h.nu]

theorem speed_analytic : AnalyticOnNhd ℝ (kneserSpeed L) (Icc 0 1) :=
  fun x hx => analyticAt_const.div ((kneser_spec_of_certificate h).analytic.deriv x hx)
    ((kneser_data_of_certificate h).2.2 x hx).ne'

theorem speed_pos : ∀ x ∈ Icc (0:ℝ) 1, 0 < kneserSpeed L x := by
  have hd := (kneser_data_of_certificate h).2.2
  exact fun x hx => div_pos (hd _ (left_mem_Icc.mpr zero_le_one)) (hd x hx)

theorem time_eq (hx : x ∈ Icc 0 1) :
    time (kneserSpeed L) x = (kneser L x + 1) / deriv (kneser L) 0 := by
  have ha := (kneser_spec_of_certificate h).analytic.mono
    (show uIcc 0 x ⊆ Icc 0 1 by rw [uIcc_of_le hx.1]; exact Icc_subset_Icc_right hx.2)
  simp only [time,kneserSpeed,inv_div]
  rw [intervalIntegral.integral_div,
    intervalIntegral.integral_deriv_eq_sub' _ rfl (fun t ht => (ha t ht).differentiableAt)
      ha.deriv.continuousOn, (kneser_data_of_certificate h).1, sub_neg_eq_add]

theorem abel_eq : EqOn (recoveredAbel (kneserSpeed L)) (kneser L) (Icc 0 1) := by
  obtain ⟨_,h₁,hd⟩ := kneser_data_of_certificate h
  intro x hx
  rw [recoveredAbel,time_eq h hx,time_eq h (right_mem_Icc.mpr zero_le_one),h₁,zero_add,
    div_div_div_cancel_right₀ (hd _ (left_mem_Icc.mpr zero_le_one)).ne',div_one,
    add_sub_cancel_right]

theorem inverse_eq (hw : Speed a b (kneserSpeed L)) :
    EqOn (recoveredInverse (kneserSpeed L)) (kneserInverse L) (Icc (-1) 0) := by
  have hb := (kneser_laws_of_certificate h).bijective
  intro y hy
  obtain ⟨x,hx,rfl⟩ := hb.surjOn hy
  rw [kneserInverse,hb.invOn_invFunOn.1 hx,← abel_eq h hx]
  exact (Recover.inverse hw).1 hx

/-- Equality of the ambient complex jets with the real jets on the real axis. -/
theorem tower_jets (j : ℕ) (hx : -2 < x) :
    AnalyticAt ℂ (iteratedDeriv j (kneserTower L)) x ∧
    AnalyticAt ℝ (iteratedDeriv j (heightExtension L (kneserInverse L))) x ∧
    iteratedDeriv j (kneserTower L) x =
      Complex.ofReal (iteratedDeriv j (heightExtension L (kneserInverse L)) x) := by
  induction j generalizing x with
  | zero =>
    simp only [iteratedDeriv_zero]
    exact ⟨(kneserTower_spec_of_certificate h).analytic _ (Slit.real_mem.mpr hx),
      kneser_height_analytic_of_certificate h _ hx,kneserTower_real_of_certificate h hx⟩
  | succ j ih =>
    obtain ⟨hc,hr,_⟩ := ih hx
    have he : (fun t : ℝ => iteratedDeriv j (kneserTower L) t) =ᶠ[𝓝 x]
        (fun t : ℝ => Complex.ofReal (iteratedDeriv j (heightExtension L (kneserInverse L)) t)) :=
      (isOpen_Ioi.eventually_mem hx).mono fun _ ht => (ih ht).2.2
    simp only [iteratedDeriv_succ]
    exact ⟨hc.deriv,hr.deriv,hc.differentiableAt.hasDerivAt.comp_ofReal.deriv.symm.trans
      (he.deriv_eq.trans hr.differentiableAt.hasDerivAt.ofReal_comp.deriv)⟩

variable (ha : HasAtlas L) (hM : 0 ≤ M) (hf : ∀ n, WithinFactor L M n (F n))
include ha hM hf

theorem speed_rate (j : ℕ) :
    UniformRate (exponent L) (fun n => iteratedDerivWithin j (F n) (Icc 0 1))
      (iteratedDerivWithin j (kneserSpeed L) (Icc 0 1)) (Icc 0 1) := by
  obtain ⟨_,_,_,_,_,r⟩ := ha
  apply atlas_rate r h.root.Lpos (Parameters.certified h) F (fun n => (hf n).1)
    (Real.sqrt_nonneg M) _ j
  refine Eventually.of_forall fun n g hg => ?_
  rw [Real.sq_sqrt hM]
  exact (hf n).2.trans (mul_le_mul_of_nonneg_left
    ((minimumSequence_minimizes h.root.Lpos n).2 g hg) hM)

/-- Any smooth extensions of the interval representatives may be used. -/
theorem extension_rate (hc : ∀ n : ℕ, ContDiff ℝ n (v n))
    (he : ∀ n, EqOn (F n) (v n) (Icc 0 1)) :
    AllRates (exponent L) v (kneserSpeed L) (Icc 0 1) := by
  have hr (j : ℕ) : ∀ᶠ n in atTop, ∀ x ∈ Icc (0:ℝ) 1, ContDiffAt ℝ j (v n) x :=
    (eventually_ge_atTop j).mono fun n hn _ _ => (hc n).contDiffAt.of_le (by exact_mod_cast hn)
  have hp := speed_analytic h
  intro j
  refine ⟨by linarith [exponent_gt_six h],hp,hr j,fun i _ => ?_⟩
  have hd := uniqueDiffOn_Icc (zero_lt_one : (0:ℝ) < 1)
  apply (speed_rate h ha hM hf i).congr
    (fun _ hx => iteratedDerivWithin_eq_iteratedDeriv hd (hp _ hx).contDiffAt hx)
  filter_upwards [hr i] with n hn x hx
  exact (iteratedDerivWithin_congr (he n) hx).trans
    (iteratedDerivWithin_eq_iteratedDeriv hd (hn x hx) hx)

end TetrationEnergy.Single.RangeProof

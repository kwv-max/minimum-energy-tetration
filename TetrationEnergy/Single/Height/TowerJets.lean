import TetrationEnergy.Single.ActualRate
import Mathlib.Analysis.Complex.RealDeriv

/-! Compare the ambient complex derivatives of the Kneser function
directly with the real derivatives of the approximants. -/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single
open Set Filter Topology

variable {L : ℝ} {F : ℕ → ℝ → ℝ} {x : ℝ}
variable (hl : L = Real.log 2 ∨ L = 1)
private theorem analytic_deriv_at {g : ℝ → ℝ} (hg : AnalyticAt ℝ g x) (j : ℕ) :
    AnalyticAt ℝ (iteratedDeriv j g) x := by
  induction j with
  | zero => simpa only [iteratedDeriv_zero]
  | succ j ih => rw [iteratedDeriv_succ]; exact ih.deriv

include hl

theorem kneserTower_jets (j : ℕ) (hx : -2 < x) :
    AnalyticAt ℂ (iteratedDeriv j (kneserTower L)) x ∧
    iteratedDeriv j (kneserTower L) x =
      Complex.ofReal (iteratedDeriv j (heightExtension L (kneserInverse L)) x) := by
  induction j generalizing x with
  | zero =>
    rw [iteratedDeriv_zero,iteratedDeriv_zero]
    exact ⟨(kneserTower_regular hl (Slit.real_mem.mpr hx)).1,kneserTower_real hl hx⟩
  | succ j ih =>
    have hh := ih hx
    have he : (fun t : ℝ => iteratedDeriv j (kneserTower L) t) =ᶠ[𝓝 x]
        (fun t : ℝ => Complex.ofReal (iteratedDeriv j (heightExtension L (kneserInverse L)) t)) :=
      (isOpen_Ioi.eventually_mem hx).mono fun _ ht => (ih ht).2
    have hr := (analytic_deriv_at (kneser_height_analytic hl x hx) j).differentiableAt.hasDerivAt
    rw [iteratedDeriv_succ,iteratedDeriv_succ]
    exact ⟨hh.1.deriv,hh.1.differentiableAt.hasDerivAt.comp_ofReal.deriv.symm.trans
      (he.deriv_eq.trans hr.ofReal_comp.deriv)⟩

theorem kneserTower_chain (hx : x ∈ Icc (0:ℝ) 1) :
    deriv (kneserTower L) ↑(kneser L x) * Complex.ofReal (deriv (kneser L) x) = 1 := by
  have ht : -2 < kneser L x := lt_of_lt_of_le (by norm_num)
    (((kneser_spec hl).bijective hl).mapsTo hx).1
  have hd := (kneserTower_jets hl 1 ht).2
  rw [iteratedDeriv_one,iteratedDeriv_one] at hd
  let H := heightExtension L (kneserInverse L)
  have hu : AnalyticAt ℝ H (kneser L x) := kneser_height_analytic hl _ ht
  have ha := (kneser_spec hl).analytic _ hx
  have he : H ∘ kneser L =ᶠ[𝓝 x] id :=
    ((hu.comp ha).frequently_eq_iff_eventually_eq analyticAt_id).mp
      ((frequently_mem_iff_neBot.mpr (uniqueDiffOn_Icc zero_lt_one x hx).accPt).mono
        fun _ hy => kneser_height_left hl hy)
  have hn := (hu.differentiableAt.hasDerivAt.comp x ha.differentiableAt.hasDerivAt).deriv
  rw [he.deriv_eq,deriv_id] at hn
  rw [hd,← Complex.ofReal_mul,← hn,Complex.ofReal_one]

/-- The limiting speed is a ratio of derivatives of complex tetration. -/
theorem kneserSpeed_tower (hx : x ∈ Icc (0:ℝ) 1) :
    Complex.ofReal (kneserSpeed L x) =
      deriv (kneserTower L) ↑(kneser L x) / deriv (kneserTower L) (-1) := by
  have h₁ := kneserTower_chain hl (left_mem_Icc.mpr zero_le_one)
  rw [((kneser_spec hl).data hl).1,Complex.ofReal_neg,Complex.ofReal_one] at h₁
  have h₂ := kneserTower_chain hl hx
  rw [kneserSpeed,Complex.ofReal_div,div_eq_div_iff
    (right_ne_zero_of_mul (h₂.trans_ne one_ne_zero))
    (left_ne_zero_of_mul (h₁.trans_ne one_ne_zero)),mul_comm,h₁,h₂]

/-- The approximations are evaluated at real heights. The derivatives
on the right are the actual complex derivatives on the slit plane. -/
theorem original_tower_rate
    (hf : ∀ᶠ k in atTop, MinimizingFunction (k-1) L (F k)) (j : ℕ)
    {K : Set ℝ} (hK : IsCompact K) (hs : K ⊆ Ioi (-2)) :
    ∃ C > (0:ℝ), ∀ᶠ k in atTop, ∀ x ∈ K,
      ‖Complex.ofReal (iteratedDeriv j (heightExtension L (recoveredInverse (F k))) x) -
        iteratedDeriv j (kneserTower L) x‖ ≤ C * (k:ℝ)^(-Rate.exponent L) := by
  obtain ⟨C,hC,hb⟩ := original_height_rate hl hf j hK hs
  refine ⟨C,hC,?_⟩
  filter_upwards [hb] with k hk x hx
  rw [(kneserTower_jets hl j (hs hx)).2,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  exact hk _ hx

end TetrationEnergy.Single

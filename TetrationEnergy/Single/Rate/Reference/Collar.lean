import TetrationEnergy.Single.Rate.Reference.CollarEdge

/-! The two boundary collars from a single left-end expansion.
The same entire interpolant M and the same width work on both arcs. -/

set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Rate
open Set Filter Topology
open scoped Real ComplexConjugate

namespace Collar
variable {T ν ε a b y : ℝ} {k : ℕ} {J S M V E : ℂ → ℂ}

/-- Fill the compact rectangle between the two tails. -/
theorem full_bound (ha : AnalyticOnNhd ℂ E (collar a b))
    (he : ∃ R C : ℝ, 0 < R ∧ 0 < C ∧ ∀ z ∈ collar a b, R < |z.re| →
      ‖E z‖ ≤ C * Real.exp (-ν*|z.re|)) :
    ∃ C : ℝ, 0 < C ∧ ∀ z ∈ collar a b, ‖E z‖ ≤ C * Real.exp (-ν*|z.re|) := by
  obtain ⟨R,C,_,hC,hb⟩ := he
  have hc : ContinuousOn (fun z => ‖E z‖ * Real.exp (ν*|z.re|)) (box R a b) :=
    (ha.continuousOn.norm.mono (fun _ hz => hz.2)).mul
      (continuous_const.mul Complex.continuous_re.abs).rexp.continuousOn
  obtain ⟨B,hB⟩ := (box_compact R a b).exists_bound_of_continuousOn hc
  refine ⟨max C B,lt_max_of_lt_left hC,fun z hz => ?_⟩
  rcases le_or_gt |z.re| R with hx|hx
  · rw [neg_mul,Real.exp_neg,← div_eq_mul_inv,le_div_iff₀ (Real.exp_pos _)]
    have hh := hB z ⟨hx,hz⟩
    rw [Real.norm_of_nonneg (by positivity)] at hh
    exact hh.trans (le_max_right _ _)
  exact (hb z hz hx).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)

theorem tail (hT : T ∈ Ioo (0:ℝ) π) (m : Model T k J M)
    (w : Wide T ν ε S J V) (s : Side ε a b y) (hk : ν ≤ k) :
    TailStrip T ν a b y S M (error T y V M) :=
  ⟨analytic_error hT m w s,error_trace hT w s M,
    full_bound (analytic_error hT m w s) (exterior_error hT m w s hk)⟩

end Collar

theorem collarData {T ν : ℝ} {S : ℂ → ℂ} (hT : T ∈ Ioo (0:ℝ) π) (_hν : 2 < ν)
    (ha : AnalyticOnNhd ℂ S (away T)) (hs : ∀ w ∈ away T, S (conj w) = conj (S w))
    (he : EndExpansion T ν S) : CollarData T ν S := by
  obtain ⟨J,V,ε,hj,h₀,w⟩ := Collar.extend hT ha hs he
  obtain ⟨k,hk⟩ := exists_nat_gt ν
  obtain ⟨M,m⟩ := Collar.model_exists hT k hj h₀
  exact ⟨M,Collar.error T 0 V M,Collar.error T π V M,ε,
    ⟨w.size.1,by linarith only [w.size.2,Real.pi_gt_three]⟩,
    fun z _ => (m.entire z).differentiableAt.differentiableWithinAt,m.control,
    Collar.tail hT m w (Collar.side_zero w.size) hk.le,
    Collar.tail hT m w (Collar.side_pi w.size) hk.le⟩

end TetrationEnergy.Single.Rate

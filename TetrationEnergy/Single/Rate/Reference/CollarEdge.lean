import TetrationEnergy.Single.Rate.Reference.CollarExtend

/-! The reflected strip coordinates are evaluated on a collar inside
the original strip. Their differences from the entire interpolant
decay at the same rate on both ends. -/

set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Rate.Collar
open Complex Set Filter Topology Strip
open scoped Real ComplexConjugate

structure Side (ε a b y : ℝ) : Prop where
  endpoint : y = 0 ∨ y = π
  contained : collar a b ⊆ closedStrip
  reflected : MapsTo (flip y) (collar a b) (collar (-ε) (π+ε))

def error (T y : ℝ) (V M : ℂ → ℂ) (z : ℂ) : ℂ := V (flip y z) - M (chi T z)

variable {T ν ε a b y : ℝ} {k : ℕ} {J S M V : ℂ → ℂ}

theorem side_zero (hε : ε ∈ Ioc (0:ℝ) 1) : Side ε 0 ε 0 := by
  refine ⟨Or.inl rfl,fun _ hz => ⟨hz.1,?_⟩,fun z hz => ?_⟩
  · linarith only [hz.2,hε.2,Real.pi_gt_three]
  change (flip 0 z).im ∈ Icc _ _
  rw [flip_im]
  constructor <;> linarith only [hz.1,hz.2,hε.1,Real.pi_pos]

theorem side_pi (hε : ε ∈ Ioc (0:ℝ) 1) : Side ε (π-ε) π π := by
  refine ⟨Or.inr rfl,fun _ hz => ⟨?_,hz.2⟩,fun z hz => ?_⟩
  · linarith only [hz.1,hε.2,Real.pi_gt_three]
  change (flip π z).im ∈ Icc _ _
  rw [flip_im]
  constructor <;> linarith only [hz.1,hz.2,hε.1,Real.pi_pos]

variable (hT : T ∈ Ioo (0:ℝ) π) (m : Model T k J M)
  (w : Wide T ν ε S J V) (s : Side ε a b y)
include hT m w s

theorem analytic_error : AnalyticOnNhd ℂ (error T y V M) (collar a b) := by
  have hd : AnalyticOnNhd ℂ (flip y) (collar a b) := by
    intro z _
    unfold flip
    fun_prop
  exact (w.analytic.comp hd s.reflected).sub
    (fun z hz => (m.entire _).comp (chi_analytic hT (s.contained hz)))

omit m in
theorem error_trace (M : ℂ → ℂ) (z : ℂ) (hz : z.im = y) :
    error T y V M z = S (conj (chi T z)) - M (chi T z) := by
  have hm : z ∈ closedStrip := by
    change z.im ∈ Icc _ _
    rw [hz]
    rcases s.endpoint with hy|hy <;> rw [hy] <;> simp [Real.pi_pos.le]
  have hr : -conj z ∈ closedStrip := by simpa [closedStrip] using hm
  rw [error,flip_edge hz,w.basic _ hr,chi_reflect hT hm]

theorem right_error (hk : ν ≤ k) :
    ∃ R C : ℝ, 0 < R ∧ 0 < C ∧ ∀ z ∈ collar a b, R < z.re →
      ‖error T y V M z‖ ≤ C * Real.exp (-ν*z.re) := by
  obtain ⟨B,R,hB,hR,hb⟩ := m.right hT hk
  obtain ⟨Q,C,hQ,hC,hc⟩ := w.left
  refine ⟨max R (-Q),C+B,lt_max_of_lt_left hR,add_pos hC hB,fun z hz hx => ?_⟩
  have hi := s.reflected hz
  have hi' : (flip y z).im ∈ Icc (-1) (π+1) :=
    ⟨by linarith only [hi.1,w.size.2],by linarith only [hi.2,w.size.2]⟩
  obtain ⟨hx₁,hx₂⟩ := max_lt_iff.mp hx
  have ht := hc (flip y z) hi' (by rw [flip_re];linarith only [hx₂])
  rw [chi_flip T s.endpoint,flip_re,mul_neg,← neg_mul] at ht
  have hh := add_le_add ht (hb z (s.contained hz) hx₁.le)
  rw [error,add_mul]
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans hh

theorem exterior_error (hk : ν ≤ k) :
    ∃ R C : ℝ, 0 < R ∧ 0 < C ∧ ∀ z ∈ collar a b, R < |z.re| →
      ‖error T y V M z‖ ≤ C * Real.exp (-ν*|z.re|) := by
  obtain ⟨R,C,hR,hC,hb⟩ := right_error hT m w s hk
  refine ⟨R,C,hR,hC,fun z hz hx => ?_⟩
  rcases le_or_gt 0 z.re with hp|hp
  · rw [abs_of_nonneg hp] at hx ⊢
    exact hb z hz hx
  rw [abs_of_neg hp] at hx ⊢
  have hm : -conj z ∈ collar a b := by simpa [collar] using hz
  have hh := hb _ hm (by simpa only [neg_re,conj_re] using hx)
  have he : (flip y z).re ≠ 0 := by rw [flip_re]; exact neg_ne_zero.mpr hp.ne
  rw [error,flip_reflect,w.symmetry _ he,chi_reflect hT (s.contained hz),m.symmetry,
    ← map_sub,norm_conj,neg_re,conj_re] at hh
  exact hh

end TetrationEnergy.Single.Rate.Collar

import TetrationEnergy.Single.ComplexSeam
import TetrationEnergy.WeldingIntegral

/-!
Conditional estimate for the single-order problem. The data required here
are estimates BEFORE the absorption step. In particular, the error may
contain an uncontrolled real-interval term. No uniform stability is assumed.
-/
noncomputable section
namespace TetrationEnergy.Single
open Set MeasureTheory Filter Topology Welding
variable {n : ℕ} {κ L : ℝ}

abbrev Gauge := (n : ℕ) → Data n → ℝ

def cost (κ : ℝ) (d : Data n) := 1 + κ^(n+1) * ‖d.tail‖

theorem cost_ge_one (hκ : 1 < κ) (d : Data n) : 1 ≤ cost κ d := by
  have hk : 0 < κ := by linarith
  unfold cost
  exact le_add_of_nonneg_right (by positivity)

/-- Four frequency traces after the strip change of variable. -/
def ModeBounds (u δ m C N S M : ℝ) : Prop :=
  ∃ l b c r : ℝ → ℂ,
    (∀ᵐ s : ℝ, c s = Real.exp (-Real.pi*s) * l s) ∧
    (∀ᵐ s : ℝ, r s = Real.exp (-Real.pi*s) * b s) ∧
    Integrable (sizeAt l b c r) ∧ Integrable (formAt l b c r) ∧
    Integrable (errorAt u δ l b c r) ∧
    m*N^2 ≤ (∫ s : ℝ, sizeAt l b c r s) ∧
    (∫ s : ℝ, formAt l b c r s) ≤ C*N*S ∧
    (∫ s : ℝ, errorAt u δ l b c r s) ≤ m/144008*N^2 + C*(S+M)^2

/-- This input is still to be verified for the actual charts. -/
def StripEstimates (L κ : ℝ) (N : Gauge) : Prop :=
  ∃ u δ m C : ℝ, 0.295 ≤ u ∧ u ≤ 0.52 ∧ 1.28 ≤ δ ∧ δ ≤ 1.68 ∧
    0 < m ∧ 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ d : Data n, d.Glued L →
    ∀ M : ℝ, (∀ x ∈ Icc (0:ℝ) 1, |d.left x| ≤ M) →
    ModeBounds u δ m C (N n d) (cost κ d) M

theorem absorb_modes {u δ m C N S M : ℝ}
    (hu : 0.295 ≤ u) (hU : u ≤ 0.52) (hd : 1.28 ≤ δ) (hD : δ ≤ 1.68)
    (hm : 0 < m) (hC : 0 < C) (hS : 0 < S) (hM : 0 ≤ M)
    (h : ModeBounds u δ m C N S M) :
    N ≤ (1 + 144408*C/m)*(S+M) := by
  obtain ⟨l,b,c,r,hc,hr,hi,hj,hk,ha,hb,he⟩ := h
  have hi' := ha.trans (integral_bound hu hU hd hD l b c r hc hr hi hj hk)
  have hq : m*N^2 ≤ 400*C*N*S + 144008*C*(S+M)^2 := by linarith
  have hsm : 0 < S+M := by positivity
  by_cases hle : N ≤ S+M
  · rw [add_mul,one_mul]
    exact hle.trans (le_add_of_nonneg_right (by positivity))
  have hn : 0 < N := hsm.trans (not_le.mp hle)
  have h1 := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hM : S ≤ S+M)
    (show 0 ≤ 400*C*N by positivity)
  have h2 := mul_le_mul_of_nonneg_left (not_le.mp hle).le
    (show 0 ≤ 144008*C*(S+M) by positivity)
  have h3 : N ≤ 144408*C/m*(S+M) := by
    rw [div_mul_eq_mul_div,le_div_iff₀ hm]
    apply le_of_mul_le_mul_right _ hn
    linarith
  rw [add_mul,one_mul]
  exact h3.trans (le_add_of_nonneg_left hsm.le)

def WithInterval (L κ : ℝ) (N : Gauge) : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ᶠ n : ℕ in atTop, ∀ d : Data n, d.Glued L →
    ∀ M : ℝ, (∀ x ∈ Icc (0:ℝ) 1, |d.left x| ≤ M) → N n d ≤ K*(cost κ d + M)

theorem boundary_with_interval {N : Gauge} (hκ : 1 < κ)
    (hs : StripEstimates L κ N) : WithInterval L κ N := by
  obtain ⟨u,δ,m,C,hu,hU,hd,hD,hm,hC,hs⟩ := hs
  refine ⟨1 + 144408*C/m,by positivity,?_⟩
  filter_upwards [hs] with n hn
  intro d hg M hM
  exact absorb_modes hu hU hd hD hm hC (lt_of_lt_of_le zero_lt_one (cost_ge_one hκ d))
    ((abs_nonneg _).trans (hM 0 (left_mem_Icc.mpr zero_le_one))) (hn d hg M hM)

end TetrationEnergy.Single

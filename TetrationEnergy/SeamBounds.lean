import TetrationEnergy.PairedChart
import TetrationEnergy.UnitParts

/-! 중심 전개와 중간 경로의 오차를 동일한 지수율로 묶는다. -/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Seam
open Set Sector MeasureTheory Jets Filter Topology

variable {k : ℕ} {Y L m C H : ℝ} {T : Set ℂ} {u : Space k}
  {A : Abel} {a b : Corner Y L m}

abbrev Pk (u : Space k) (m : ℝ) := poly k (m:ℂ) (taylor u m)
abbrev Jk (u : Space k) (L m : ℝ) := defect k (m:ℂ) (taylor u m) L

theorem poly_self (u : Space k) (hk : 3 ≤ k) (x : ℝ) :
    Pk u x x = ↑(primitive u x) := by
  unfold Pk poly
  rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (by omega : 0 < k))]
  · simp [taylor]
  · intro i _ hi
    simp [zero_pow hi]

def Size (Y L m β : ℝ) (k : ℕ) :=
  (rawBudget Y + cost Y L m) * Real.log k / Real.exp (k*β)

def Estimates (Y L m β : ℝ) (T : Set ℂ) (u : Space k) :=
  (∀ x ∈ unitI, ‖Pk u m x - ↑(primitive u x)‖ ≤ Size Y L m β k) ∧
  (∀ z ∈ T, ‖Jk u L m z‖ ≤ Size Y L m β k)

theorem estimates (hy : 0 < Y) (hl : 0 ≤ L) (hm : m ∈ unitI) (hπ : L*Y ≤ Real.pi)
    (h0 : 0 ∈ lens Y L m) (hc : IsCompact T) (hs : T ⊆ lens Y L m) :
    ∃ β : ℝ, 0 < β ∧ ∀ᶠ k : ℕ in atTop, ∀ u ∈ Admissible k L,
      energy Y⁻¹ u ≤ (Real.log k)^2 → Estimates Y L m β T u := by
  obtain ⟨d,hd,hk⟩ := propagate hy (lens_connected hl hm.1 hπ h0) (Subset.refl _)
    ⟨0,h0,seed_of_shift hy h0 (shift_of_parts partsOnUnit hm)⟩ hc hs
  obtain ⟨r,hr,hr'⟩ := exists_between (max_lt (show Y/2 < Y by linarith)
    (max_lt h0.1 h0.2))
  obtain ⟨h₁,h₂⟩ := max_lt_iff.mp hr
  have hr0 : 0 < r := by linarith
  have hd' := Real.log_pos ((one_lt_div hr0).mpr hr')
  refine ⟨min (Real.log (Y/r)) d,lt_min hd' hd,?_⟩
  filter_upwards [hk,eventually_ge_atTop 3] with k h h3 u hu he
  have hl0 := Real.log_nonneg (show (1:ℝ) ≤ k by exact_mod_cast (show 1 ≤ k by omega))
  have hraw : 0 ≤ rawBudget Y := by unfold rawBudget; positivity
  have hcost : 0 ≤ cost Y L m := by unfold cost; positivity
  have aux (v d' : ℝ) (hv : 0 ≤ v) (hv' : v ≤ rawBudget Y + cost Y L m)
      (hd'' : min (Real.log (Y/r)) d ≤ d') :
      v * Real.log k / Real.exp (k*d') ≤ Size Y L m (min (Real.log (Y/r)) d) k := by
    apply (div_le_div_of_nonneg_left (mul_nonneg hv hl0) (Real.exp_pos _)
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hd'' (Nat.cast_nonneg k)))).trans
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hv' hl0) (Real.exp_pos _).le
  constructor
  · intro x hx
    obtain ⟨ha,hb⟩ := max_lt_iff.mp h₂
    have hmx : ‖(x:ℂ)-(m:ℂ)‖ ≤ r := by
      rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
      have hm₀ : |m| < r := by simpa using ha
      have hm₁ : |1-m| < r := by
        simpa [expMap,← Complex.ofReal_one,← Complex.ofReal_sub] using hb
      rw [abs_lt] at hm₀ hm₁
      exact abs_le.mpr ⟨by linarith [hx.1],by linarith [hx.2]⟩
    have hb' := shift_decay_of_bound hy h₁.le h3 he (shift_bound partsOnUnit hm h3 hu.1 hx hmx
      (by simpa using hr0.le))
    rw [← poly_self u h3 x]
    exact hb'.trans (aux _ _ hraw (le_add_of_nonneg_right hcost) (min_le_left _ _))
  · intro z hz
    exact (h u hu he z hz).trans (aux _ _ hcost (le_add_of_nonneg_left hraw) (min_le_right _ _))

theorem Cut.bulk_bound {x : ℂ} (q : Cut A a b T C H x)
    {M : ℝ} (h : ∀ z ∈ T, ‖Jk u L m z‖ ≤ M) (hC : 0 ≤ C) :
    ‖q.bulk u‖ ≤ C * M := by
  unfold bulk Edge.pair
  apply (norm_setIntegral_le_of_norm_le_const (C := C * M) measure_Icc_lt_top _).trans
  · simp [Measure.real,Real.volume_Icc]
  intro t ht
  rw [paired_density (q.glued _ (Or.inr (Or.inr rfl)) t ht),norm_mul]
  exact (mul_le_mul_of_nonneg_right (q.middle t ht).2 (norm_nonneg _)).trans
    (mul_le_mul_of_nonneg_left (h _ (q.middle t ht).1) hC)

end TetrationEnergy.Seam

import TetrationEnergy.Single.Rate.Near.Family
import TetrationEnergy.Single.Height.TowerJets

/-! One error bound for all competitors within a fixed energy factor.
The constants and the threshold are independent of the competitor. -/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single
open Set Filter Topology
variable {L M E E' : ℝ} {j : ℕ} {K : Set ℝ} {g : ℝ → ℝ}

structure CoordinateBounds (L : ℝ) (j : ℕ) (K : Set ℝ) (g : ℝ → ℝ) (E : ℝ) : Prop where
  speed : ∀ x ∈ Icc (0:ℝ) 1, |iteratedDerivWithin j g (Icc 0 1) x -
    iteratedDerivWithin j (kneserSpeed L) (Icc 0 1) x| ≤ E
  abel : ∀ x ∈ Icc (0:ℝ) 1, |iteratedDerivWithin j (recoveredAbel g) (Icc 0 1) x -
    iteratedDerivWithin j (kneser L) (Icc 0 1) x| ≤ E
  inverse : ∀ x ∈ Icc (-1:ℝ) 0, |iteratedDerivWithin j (recoveredInverse g) (Icc (-1) 0) x -
    iteratedDerivWithin j (kneserInverse L) (Icc (-1) 0) x| ≤ E
  tower : ∀ x ∈ K, ‖Complex.ofReal (iteratedDeriv j (recoveredTower L g) x) -
    iteratedDeriv j (kneserTower L) x‖ ≤ E

theorem CoordinateBounds.mono (h : CoordinateBounds L j K g E) (he : E ≤ E') :
    CoordinateBounds L j K g E' :=
  ⟨fun _ hx => (h.speed _ hx).trans he,fun _ hx => (h.abel _ hx).trans he,
    fun _ hx => (h.inverse _ hx).trans he,fun _ hx => (h.tower _ hx).trans he⟩

namespace Rate
variable (hl : L = Real.log 2 ∨ L = 1) (hM : 0 ≤ M)
include hl hM

theorem family_bounds (j : ℕ) (hK : IsCompact K) (hs : K ⊆ Ioi (-2))
    (F : ℕ → ℝ → ℝ) (hf : ∀ n, WithinFactor L M n (F n)) :
    ∃ C > (0:ℝ), ∀ᶠ n in atTop,
      CoordinateBounds L j K (F n) (C * decay (exponent L) n) := by
  obtain ⟨⟨A,hA,ha⟩,⟨B,hB,hb⟩,⟨D,hD,hd⟩⟩ := family_rates hl hM hf j hK hs
  obtain ⟨S,hS,hv⟩ := uniform_near hl hM j
  refine ⟨S+A+B+D,by positivity,?_⟩
  filter_upwards [ha,hb,hd,hv] with n h₁ h₂ h₃ h₄
  have hm {c : ℝ} (hc : c ≤ S+A+B+D) :
      c * decay (exponent L) n ≤ (S+A+B+D) * decay (exponent L) n :=
    mul_le_mul_of_nonneg_right hc (by unfold decay; positivity)
  refine ⟨fun _ hx => (h₄ _ (hf n).1 (hf n).2 _ hx).trans (hm (by linarith)),
    fun _ hx => (h₁ _ hx).trans (hm (by linarith)),
    fun _ hx => (h₂ _ hx).trans (hm (by linarith)),?_⟩
  intro x hx
  rw [(kneserTower_jets hl j (hs hx)).2,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  exact (h₃ _ hx).trans (hm (by linarith))

theorem uniform_coordinates (j : ℕ) (hK : IsCompact K) (hs : K ⊆ Ioi (-2)) :
    ∃ C > (0:ℝ), ∀ᶠ n in atTop, ∀ g, WithinFactor L M n g →
      CoordinateBounds L j K g (C * decay (exponent L) n) := by
  let R := max M 1
  let Q := fun C n g => CoordinateBounds L j K g (C * decay (exponent L) n)
  have hn (n : ℕ) : 0 ≤ derivativeEnergy n (minimumSequence L n) :=
    energyAt_nonneg (n+1) _
  have hm (n : ℕ) : WithinFactor L R n (minimumSequence L n) :=
    ⟨(minimumSequence_minimizes (certificate_of_base hl).root.Lpos n).1,
      le_mul_of_one_le_left (hn n) (le_max_right _ _)⟩
  have hmono {C B : ℝ} {n : ℕ} {f : ℝ → ℝ} (h : C ≤ B) (hq : Q C n f) : Q B n f :=
    hq.mono (mul_le_mul_of_nonneg_right h (by unfold decay; positivity))
  obtain ⟨C,hC,hb⟩ := uniform_of_sequences (WithinFactor L R) Q (minimumSequence L)
    hm hmono (family_bounds hl (hM.trans (le_max_left _ _)) j hK hs)
  refine ⟨C,hC,?_⟩
  filter_upwards [hb] with n hb' f hf
  exact hb' f ⟨hf.1,hf.2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (hn n))⟩

end Rate
end TetrationEnergy.Single

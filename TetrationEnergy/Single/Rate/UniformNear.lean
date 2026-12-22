import TetrationEnergy.Single.Rate.JetRate

/-!
# A single rate bound for all competitors at each order

A divergent sequence of putative constants would give bad competitors
at arbitrarily large orders. Pass to distinct increasing orders and use
the minimizing polynomial at all other orders. The sequence estimate
then contradicts the chosen violations.
-/

set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Rate
open Set Filter Topology

theorem uniform_of_sequences {α : Type*} (P : ℕ → α → Prop) (Q : ℝ → ℕ → α → Prop)
    (f₀ : ℕ → α) (h₀ : ∀ n, P n (f₀ n))
    (hmono : ∀ {C B : ℝ} {n : ℕ} {f : α}, C ≤ B → Q C n f → Q B n f)
    (hb : ∀ F : ℕ → α, (∀ n, P n (F n)) → ∃ C > (0:ℝ), ∀ᶠ n in atTop, Q C n (F n)) :
    ∃ C > (0:ℝ), ∀ᶠ n in atTop, ∀ f, P n f → Q C n f := by
  classical
  by_contra hn
  have hbad (i : ℕ) : ∃ n ≥ i, ∃ f, P n f ∧ ¬ Q ((i:ℝ)+1) n f := by
    by_contra! h
    exact hn ⟨(i:ℝ)+1,by positivity,eventually_atTop.mpr ⟨i,h⟩⟩
  choose u hu f hf hq using hbad
  obtain ⟨φ,hφ,hψ⟩ := strictMono_subseq_of_id_le hu
  let F := Function.extend (u ∘ φ) (f ∘ φ) f₀
  have heq (i : ℕ) : F ((u ∘ φ) i) = f (φ i) := hψ.injective.extend_apply _ _ i
  have hF (n : ℕ) : P n (F n) := by
    by_cases hm : ∃ i, (u ∘ φ) i = n
    · obtain ⟨i,rfl⟩ := hm
      rw [heq]
      exact hf _
    · rw [show F n = f₀ n from Function.extend_apply' _ _ _ hm]
      exact h₀ n
  obtain ⟨C,_,hc⟩ := hb F hF
  have hC : ∀ᶠ i in atTop, C ≤ (φ i:ℝ) :=
    (tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop).eventually (eventually_ge_atTop C)
  obtain ⟨i,hi,hi'⟩ := ((hψ.tendsto_atTop.eventually hc).and hC).exists
  rw [heq] at hi
  exact hq (φ i) (hmono (hi'.trans (le_add_of_nonneg_right zero_le_one)) hi)

theorem uniform_near {L M : ℝ} (hl : L = Real.log 2 ∨ L = 1) (hM : 0 ≤ M) (j : ℕ) :
    ∃ C > (0:ℝ), ∀ᶠ n in atTop, ∀ f : ℝ → ℝ, AdmissibleFunction n L f →
      derivativeEnergy n f ≤ M * derivativeEnergy n (minimumSequence L n) →
      ∀ x ∈ Icc (0:ℝ) 1, |iteratedDerivWithin j f (Icc 0 1) x -
        iteratedDerivWithin j (kneserSpeed L) (Icc 0 1) x| ≤ C * decay (exponent L) n := by
  let R := max M 1
  have hR : 0 ≤ R := hM.trans (le_max_left _ _)
  have hm := minimumSequence_minimizes (certificate_of_base hl).root.Lpos
  have he (n : ℕ) : 0 ≤ derivativeEnergy n (minimumSequence L n) :=
    intervalIntegral.integral_nonneg zero_le_one (fun _ _ => sq_nonneg _)
  let P := fun n f => AdmissibleFunction n L f ∧
    derivativeEnergy n f ≤ R * derivativeEnergy n (minimumSequence L n)
  let Q := fun C n f => ∀ x ∈ Icc (0:ℝ) 1,
    |iteratedDerivWithin j f (Icc 0 1) x - iteratedDerivWithin j (kneserSpeed L) (Icc 0 1) x|
      ≤ C * decay (exponent L) n
  have h₀ (n : ℕ) : P n (minimumSequence L n) :=
    ⟨(hm n).1,le_mul_of_one_le_left (he n) (le_max_right _ _)⟩
  have hmono {C B : ℝ} {n : ℕ} {f : ℝ → ℝ} (h : C ≤ B) (hq : Q C n f) : Q B n f :=
    fun x hx => (hq x hx).trans (mul_le_mul_of_nonneg_right h (by unfold decay; positivity))
  have hseq (F : ℕ → ℝ → ℝ) (hf : ∀ n, P n (F n)) :
      ∃ C > (0:ℝ), ∀ᶠ n in atTop, Q C n (F n) := by
    apply near_rate hl F (fun n => (hf n).1) (Real.sqrt_nonneg R) _ j
    refine Eventually.of_forall fun n g hg => ?_
    rw [Real.sq_sqrt hR]
    exact (hf n).2.trans (mul_le_mul_of_nonneg_left ((hm n).2 g hg) hR)
  obtain ⟨C,hC,hb⟩ := uniform_of_sequences P Q (minimumSequence L) h₀ hmono hseq
  refine ⟨C,hC,?_⟩
  filter_upwards [hb] with n hn f hf h
  exact hn f ⟨hf,h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (he n))⟩

end TetrationEnergy.Single.Rate

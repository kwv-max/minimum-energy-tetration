import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno

/-! Equality of finite scalar jets. The product and composition rules use
only derivatives through the order of the jet, including the value. -/

set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single
open Filter Topology

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]

/-- Equality of the derivatives of two scalar functions through order n. -/
def JetEq (n : ℕ) (x : 𝕜) (f g : 𝕜 → 𝕜) : Prop :=
  ∀ j ≤ n, iteratedDeriv j f x = iteratedDeriv j g x

namespace JetEq
variable {m n : ℕ} {x : 𝕜} {f g u v : 𝕜 → 𝕜}

@[refl] theorem refl (n : ℕ) (x : 𝕜) (f : 𝕜 → 𝕜) : JetEq n x f f := fun _ _ => rfl

@[symm] theorem symm (h : JetEq n x f g) : JetEq n x g f :=
  fun j hj => (h j hj).symm

@[trans] theorem trans (h : JetEq n x f g) (k : JetEq n x g u) : JetEq n x f u :=
  fun j hj => (h j hj).trans (k j hj)

theorem of_eventuallyEq (h : f =ᶠ[𝓝 x] g) : JetEq n x f g :=
  fun j _ => (h.iteratedDeriv j).eq_of_nhds

theorem value (h : JetEq n x f g) : f x = g x := by
  simpa using h 0 (Nat.zero_le _)

theorem mono (h : JetEq n x f g) (hm : m ≤ n) : JetEq m x f g :=
  fun j hj => h j (hj.trans hm)

theorem deriv (h : JetEq (n+1) x f g) : JetEq n x (deriv f) (deriv g) := by
  intro j hj
  simpa only [iteratedDeriv_succ'] using h (j+1) (Nat.succ_le_succ hj)

theorem of_deriv (h : JetEq n x (_root_.deriv f) (_root_.deriv g)) (hv : f x = g x) :
    JetEq (n+1) x f g := by
  rintro (_ | j) hj
  · simpa using hv
  · simpa only [iteratedDeriv_succ'] using h j (Nat.le_of_succ_le_succ hj)

theorem mul_of_contDiff (h : JetEq n x f g) (k : JetEq n x u v)
    (hf : ContDiffAt 𝕜 n f x) (hg : ContDiffAt 𝕜 n g x)
    (hu : ContDiffAt 𝕜 n u x) (hv : ContDiffAt 𝕜 n v x) :
    JetEq n x (f * u) (g * v) := by
  intro j hj
  have hj' : (j : WithTop ℕ∞) ≤ n := by exact_mod_cast hj
  rw [iteratedDeriv_mul (hf.of_le hj') (hu.of_le hj'),
    iteratedDeriv_mul (hg.of_le hj') (hv.of_le hj')]
  apply Finset.sum_congr rfl
  intro i hi
  have hij := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  rw [h i (hij.trans hj), k (j-i) ((Nat.sub_le _ _).trans hj)]

theorem comp_of_contDiff (h : JetEq n (u x) f g) (k : JetEq n x u v)
    (hf : ContDiffAt 𝕜 n f (u x)) (hg : ContDiffAt 𝕜 n g (u x))
    (hu : ContDiffAt 𝕜 n u x) (hv : ContDiffAt 𝕜 n v x) :
    JetEq n x (f ∘ u) (g ∘ v) := by
  intro j hj
  have hj' : (j : WithTop ℕ∞) ≤ n := by exact_mod_cast hj
  have hg' : ContDiffAt 𝕜 n g (v x) := k.value ▸ hg
  rw [iteratedDeriv_comp_eq_sum_orderedFinpartition hf hu hj',
    iteratedDeriv_comp_eq_sum_orderedFinpartition hg' hv hj', ← k.value]
  apply Finset.sum_congr rfl
  intro c _
  rw [h c.length (c.length_le.trans hj)]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  exact k _ ((c.partSize_le i).trans hj)

variable [CompleteSpace 𝕜]

theorem mul (h : JetEq n x f g) (k : JetEq n x u v)
    (hf : AnalyticAt 𝕜 f x) (hg : AnalyticAt 𝕜 g x)
    (hu : AnalyticAt 𝕜 u x) (hv : AnalyticAt 𝕜 v x) : JetEq n x (f * u) (g * v) :=
  h.mul_of_contDiff k hf.contDiffAt hg.contDiffAt hu.contDiffAt hv.contDiffAt

theorem comp (h : JetEq n (u x) f g) (k : JetEq n x u v)
    (hf : AnalyticAt 𝕜 f (u x)) (hg : AnalyticAt 𝕜 g (u x))
    (hu : AnalyticAt 𝕜 u x) (hv : AnalyticAt 𝕜 v x) : JetEq n x (f ∘ u) (g ∘ v) :=
  h.comp_of_contDiff k hf.contDiffAt hg.contDiffAt hu.contDiffAt hv.contDiffAt

theorem add (h : JetEq n x f g) (k : JetEq n x u v)
    (hf : AnalyticAt 𝕜 f x) (hg : AnalyticAt 𝕜 g x)
    (hu : AnalyticAt 𝕜 u x) (hv : AnalyticAt 𝕜 v x) : JetEq n x (f + u) (g + v) := by
  intro j hj
  rw [iteratedDeriv_add hf.contDiffAt hu.contDiffAt,
    iteratedDeriv_add hg.contDiffAt hv.contDiffAt, h j hj, k j hj]

theorem sub (h : JetEq n x f g) (k : JetEq n x u v)
    (hf : AnalyticAt 𝕜 f x) (hg : AnalyticAt 𝕜 g x)
    (hu : AnalyticAt 𝕜 u x) (hv : AnalyticAt 𝕜 v x) : JetEq n x (f - u) (g - v) := by
  intro j hj
  rw [iteratedDeriv_sub hf.contDiffAt hu.contDiffAt,
    iteratedDeriv_sub hg.contDiffAt hv.contDiffAt, h j hj, k j hj]

theorem mul_left (h : JetEq n x u v) (hf : AnalyticAt 𝕜 f x)
    (hu : AnalyticAt 𝕜 u x) (hv : AnalyticAt 𝕜 v x) : JetEq n x (f * u) (f * v) :=
  (refl _ _ _).mul h hf hf hu hv

theorem mul_right (h : JetEq n x f g) (hf : AnalyticAt 𝕜 f x)
    (hg : AnalyticAt 𝕜 g x) (hu : AnalyticAt 𝕜 u x) : JetEq n x (f * u) (g * u) :=
  h.mul (refl _ _ _) hf hg hu hu

theorem comp_left (h : JetEq n x u v) (hf : AnalyticAt 𝕜 f (u x))
    (hu : AnalyticAt 𝕜 u x) (hv : AnalyticAt 𝕜 v x) : JetEq n x (f ∘ u) (f ∘ v) :=
  (refl _ _ _).comp h hf hf hu hv

theorem comp_right (h : JetEq n (u x) f g) (hf : AnalyticAt 𝕜 f (u x))
    (hg : AnalyticAt 𝕜 g (u x)) (hu : AnalyticAt 𝕜 u x) : JetEq n x (f ∘ u) (g ∘ u) :=
  h.comp (refl _ _ _) hf hg hu hu

end JetEq
end TetrationEnergy.Single

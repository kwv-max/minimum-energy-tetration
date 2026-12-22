import TetrationEnergy.Single.Rate.Basic
import TetrationEnergy.Single.Height.Smooth

/-! Uniform error estimates for a field and finitely many derivatives. -/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Rate
open Set Filter Topology

def UniformRate (s : ℝ) (v : ℕ → ℝ → ℝ) (w : ℝ → ℝ) (K : Set ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop, ∀ x ∈ K, |v n x - w x| ≤ C * decay s n

def SmoothRate (s : ℝ) (v : ℕ → ℝ → ℝ) (w : ℝ → ℝ) (K : Set ℝ) : Prop :=
  SmoothLimit v w K ∧
    ∀ j : ℕ, UniformRate s (fun n => iteratedDeriv j (v n)) (iteratedDeriv j w) K

variable {s : ℝ} {v t : ℕ → ℝ → ℝ} {w u : ℝ → ℝ} {K H : Set ℝ} {j : ℕ}

namespace UniformRate

theorem mono (h : UniformRate s v w K) (h' : H ⊆ K) : UniformRate s v w H := by
  obtain ⟨C,hC,h⟩ := h
  exact ⟨C,hC,h.mono fun _ hn _ hx => hn _ (h' hx)⟩

theorem congr (h : UniformRate s v w K) (hu : EqOn w u K)
    (ht : ∀ᶠ n in atTop, EqOn (v n) (t n) K) : UniformRate s t u K := by
  obtain ⟨C,hC,h⟩ := h
  refine ⟨C,hC,?_⟩
  filter_upwards [h,ht] with n hn he x hx
  rw [← hu hx,← he hx]
  exact hn x hx

theorem const (w : ℝ → ℝ) : UniformRate s (fun _ => w) w K := by
  refine ⟨1,one_pos,Eventually.of_forall fun n x hx => ?_⟩
  simp only [sub_self,abs_zero,one_mul,decay]
  positivity

end UniformRate

namespace SmoothRate

def UpTo (s : ℝ) (j : ℕ) (v : ℕ → ℝ → ℝ) (w : ℝ → ℝ) (K : Set ℝ) : Prop :=
  SmoothLimit.UpTo j v w K ∧
    ∀ k ≤ j, UniformRate s (fun n => iteratedDeriv k (v n)) (iteratedDeriv k w) K

theorem upTo (h : SmoothRate s v w K) (j : ℕ) : UpTo s j v w K :=
  ⟨h.1.upTo j,fun k _ => h.2 k⟩

theorem of_upTo (h : ∀ j, UpTo s j v w K) : SmoothRate s v w K :=
  ⟨SmoothLimit.of_upTo fun j => (h j).1,fun j => (h j).2 _ le_rfl⟩

theorem uniform (h : SmoothRate s v w K) : UniformRate s v w K := by
  simpa only [iteratedDeriv_zero] using h.2 0

theorem const (h : AnalyticOnNhd ℝ w K) : SmoothRate s (fun _ => w) w K :=
  ⟨SmoothLimit.const h,fun _ => UniformRate.const _⟩

end SmoothRate
end TetrationEnergy.Single.Rate

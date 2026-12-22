import TetrationEnergy.Single.RealFixed.HeightLimit

/-! Uniform calculus for compositions indexed by a possibly unbounded family. -/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.RealFixed
open Real Finset


open Filter Rate

/-- One uniform bound over all indices, including arbitrarily many height steps. -/
def Controlled {ι : Type} (v : ℕ → ι → ℝ) (w : ι → ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop, ∀ i,
    |v n i| ≤ C ∧ |w i| ≤ C ∧ |v n i - w i| ≤ C * decay 1 n

namespace Controlled
variable {ι : Type} {v u : ℕ → ι → ℝ} {w t : ι → ℝ}

theorem const (a : ℝ) : Controlled (fun _ (_ : ι) => a) (fun _ => a) := by
  refine ⟨|a|+1,by positivity,Eventually.of_forall fun n i => ⟨by linarith,by linarith,?_⟩⟩
  rw [sub_self,abs_zero]
  unfold decay
  positivity

theorem congr (h : Controlled v w) (ht : ∀ i, w i = t i)
    (hu : ∀ᶠ n in atTop, ∀ i, v n i = u n i) : Controlled u t := by
  obtain ⟨C,hC,h⟩ := h
  refine ⟨C,hC,?_⟩
  filter_upwards [h,hu] with n hn he i
  rw [← he i,← ht i]
  exact hn i

theorem add (h : Controlled v w) (k : Controlled u t) :
    Controlled (fun n i => v n i + u n i) (fun i => w i + t i) := by
  obtain ⟨A,hA,h⟩ := h
  obtain ⟨B,hB,k⟩ := k
  refine ⟨A+B,by positivity,?_⟩
  filter_upwards [h,k] with n hn kn i
  obtain ⟨h₁,h₂,h₃⟩ := hn i
  obtain ⟨k₁,k₂,k₃⟩ := kn i
  refine ⟨(abs_add_le _ _).trans (add_le_add h₁ k₁),
    (abs_add_le _ _).trans (add_le_add h₂ k₂),?_⟩
  rw [show v n i + u n i - (w i + t i) = (v n i - w i)+(u n i - t i) by ring,add_mul]
  exact (abs_add_le _ _).trans (add_le_add h₃ k₃)

theorem mul (h : Controlled v w) (k : Controlled u t) :
    Controlled (fun n i => v n i * u n i) (fun i => w i * t i) := by
  obtain ⟨A,hA,h⟩ := h
  obtain ⟨B,hB,k⟩ := k
  refine ⟨A*B+A*B,by positivity,?_⟩
  filter_upwards [h,k] with n hn kn i
  obtain ⟨h₁,h₂,h₃⟩ := hn i
  obtain ⟨k₁,k₂,k₃⟩ := kn i
  have he : A*B ≤ A*B+A*B := le_add_of_nonneg_right (by positivity)
  rw [abs_mul,abs_mul]
  refine ⟨(mul_le_mul h₁ k₁ (abs_nonneg _) hA.le).trans he,
    (mul_le_mul h₂ k₂ (abs_nonneg _) hA.le).trans he,?_⟩
  rw [show v n i * u n i - w i * t i =
    v n i * (u n i - t i) + (v n i - w i) * t i by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  exact (add_le_add (mul_le_mul h₁ k₃ (abs_nonneg _) hA.le)
    (mul_le_mul h₃ k₂ (abs_nonneg _) (by unfold decay; positivity))).trans_eq (by ring)

theorem sum {α : Type} (S : Finset α) {F : α → ℕ → ι → ℝ} {G : α → ι → ℝ}
    (h : ∀ j ∈ S, Controlled (F j) (G j)) :
    Controlled (fun n x => ∑ j ∈ S, F j n x) (fun x => ∑ j ∈ S, G j x) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using (const (ι:=ι) 0)
  | @insert a S ha ih =>
    simp only [sum_insert ha]
    exact (h a (mem_insert_self _ _)).add (ih fun j hj => h j (mem_insert_of_mem hj))

theorem prod {α : Type} (S : Finset α) {F : α → ℕ → ι → ℝ} {G : α → ι → ℝ}
    (h : ∀ j ∈ S, Controlled (F j) (G j)) :
    Controlled (fun n x => ∏ j ∈ S, F j n x) (fun x => ∏ j ∈ S, G j x) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using (const (ι:=ι) 1)
  | @insert a S ha ih =>
    simp only [prod_insert ha]
    exact (h a (mem_insert_self _ _)).mul (ih fun j hj => h j (mem_insert_of_mem hj))

end Controlled

end TetrationEnergy.Single.RealFixed

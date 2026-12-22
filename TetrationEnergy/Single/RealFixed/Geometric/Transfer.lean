import TetrationEnergy.Single.RealFixed.Limit
import TetrationEnergy.Single.ActualRate

/-! Converting a uniform inverse-index estimate back to any prescribed positive null sequence. -/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.RealFixed
open Real


open Filter Topology Rate Set

theorem sublevel_index {o : ℕ → ℕ} {δ : ℕ → ℝ} (hp : ∀ k, 0 < δ k)
    (h : ∀ i, δ (o i) ≤ 2 * decay 1 i) : Tendsto o atTop atTop := by
  have he : Tendsto (fun n => 2 * decay 1 n) atTop (𝓝 0) := by
    simpa only [decay,rpow_neg_one,div_eq_mul_inv] using div_order_zero 2
  apply tendsto_atTop.2
  intro m
  have ha := (eventually_all_finite (finite_Iio m)).mpr
    (fun k _ => he.eventually (gt_mem_nhds (hp k)))
  filter_upwards [ha] with n hn
  exact le_of_not_gt fun hlt => ((h n).trans_lt (hn (o n) hlt)).false

/-- Uniformity survives nonlinear changes of the index. There is no monotonicity assumption on δ. -/
theorem transfer_profile {α : Type*} (P : ℕ → α → Prop) (Q : ℝ → ℕ → α → Prop)
    (f₀ : ℕ → α) (h₀ : ∀ k, P k (f₀ k)) {δ : ℕ → ℝ} (hp : ∀ k, 0 < δ k)
    (hz : Tendsto δ atTop (𝓝 0))
    (hmono : ∀ {C B : ℝ} {k : ℕ} {f : α}, C ≤ B → Q C k f → Q B k f)
    (hb : ∀ o : ℕ → ℕ, Tendsto o atTop atTop → (∀ i, δ (o i) ≤ 2 * decay 1 i) →
      ∀ F : ℕ → α, (∀ i, P (o i) (F i)) →
      ∃ C > (0:ℝ), ∀ᶠ i in atTop, Q (C * decay 1 i) (o i) (F i)) :
    ∃ C > (0:ℝ), ∀ᶠ k in atTop, ∀ f, P k f → Q (C * δ k) k f := by
  let A := fun (n : ℕ) (z : ℕ × α) => δ z.1 ≤ 2 * decay 1 n ∧ P z.1 z.2
  let B := fun (C : ℝ) (n : ℕ) (z : ℕ × α) => Q (C * decay 1 n) z.1 z.2
  have ha (i : ℕ) : ∃ k, δ k ≤ 2 * decay 1 i :=
    (hz.eventually (gt_mem_nhds (by unfold decay; positivity :
      (0:ℝ) < 2 * decay 1 i))).exists.imp fun _ h => h.le
  choose u hu using ha
  have hm {C D : ℝ} {i} {f} (h : C ≤ D) (hf : B C i f) : B D i f :=
    hmono (mul_le_mul_of_nonneg_right h (by unfold decay; positivity)) hf
  have hseq (F : ℕ → ℕ × α) (hF : ∀ i, A i (F i)) :
      ∃ C > (0:ℝ), ∀ᶠ i in atTop, B C i (F i) := by
    have hi : ∀ i, δ (F i).1 ≤ 2 * decay 1 i := fun i => (hF i).1
    exact hb (fun i => (F i).1) (sublevel_index hp hi) hi
      (fun i => (F i).2) (fun i => (hF i).2)
  obtain ⟨C,hC,h⟩ := uniform_of_sequences A B (fun i => (u i,f₀ (u i)))
    (fun i => ⟨hu i,h₀ _⟩) hm hseq
  obtain ⟨N,hN⟩ := eventually_atTop.mp h
  refine ⟨C,hC,?_⟩
  filter_upwards [hz.eventually (gt_mem_nhds (by positivity : (0:ℝ) < 1/((N:ℝ)+1)))]
    with k hk f hf
  let i := ⌊1 / δ k⌋₊
  have hd : 0 < δ k := hp k
  have h₁ : (i:ℝ)*δ k ≤ 1 :=
    (le_div_iff₀ hd).mp (Nat.floor_le (by positivity))
  have h₂ : 1 < ((i:ℝ)+1)*δ k := (div_lt_iff₀ hd).mp (Nat.lt_floor_add_one _)
  have h₃ : δ k * ((N:ℝ)+1) < 1 := (lt_div_iff₀ (by positivity)).mp hk
  have h₄ : δ k ≤ 1 := (le_mul_of_one_le_right hd.le (by simp : 1 ≤ (N:ℝ)+1)).trans h₃.le
  have h₅ : N ≤ i := Nat.le_floor (by
    rw [le_div_iff₀ hd]
    nlinarith only [h₃,hd])
  have hu' : δ k ≤ 2 * decay 1 i := by
    rw [decay,rpow_neg_one,← div_eq_mul_inv,le_div_iff₀ (by positivity)]
    nlinarith only [h₁,h₄]
  have hv : decay 1 i ≤ δ k := by
    rw [decay,rpow_neg_one,inv_le_iff_one_le_mul₀ (by positivity)]
    exact h₂.le.trans_eq (mul_comm _ _)
  exact hmono (mul_le_mul_of_nonneg_left hv hC.le) (hN i h₅ (k,f) ⟨hu',hf⟩)

end TetrationEnergy.Single.RealFixed

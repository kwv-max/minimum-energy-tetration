import TetrationEnergy.Single.RealFixed.Controlled

/-! Uniform composition estimates from the finite chain rule. -/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.RealFixed
open Real Finset


open Set Filter Rate
namespace Controlled
variable {ι : Type} {x : ι → ℝ} {v : ℕ → ℝ → ℝ} {w : ℝ → ℝ}
  {a b : ℝ} {K : Set ℝ}

theorem of_rate (hx : ∀ i, x i ∈ K) (hv : UniformRate 1 v w K)
    {B : ℝ} (hw : ∀ y ∈ K, |w y| ≤ B) :
    Controlled (fun n i => v n (x i)) (fun i => w (x i)) := by
  obtain ⟨C,hC,h⟩ := hv
  refine ⟨C+|B|,by positivity,?_⟩
  filter_upwards [h] with n hn i
  have h₁ := hn _ (hx i)
  have h₂ := (hw _ (hx i)).trans (le_abs_self _)
  have hd : decay 1 n ≤ 1 := by
    rw [decay,rpow_neg_one]
    exact inv_le_one_of_one_le₀ (by simp)
  refine ⟨?_,h₂.trans (le_add_of_nonneg_left hC.le),h₁.trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (abs_nonneg _)) (by unfold decay; positivity))⟩
  have he := abs_sub_le (v n (x i)) (w (x i)) 0
  simp only [sub_zero] at he
  exact he.trans (add_le_add (h₁.trans (mul_le_of_le_one_right hC.le hd)) h₂)

theorem analytic_jet (h : AnalyticOnNhd ℝ w K) (j : ℕ) :
    AnalyticOnNhd ℝ (iteratedDeriv j w) K := by
  induction j with
  | zero => simpa
  | succ j ih => rw [iteratedDeriv_succ]; exact ih.deriv

theorem of_compact (hx : ∀ i, x i ∈ K) (hv : AllRates 1 v w K)
    (hK : IsCompact K) (j : ℕ) :
    Controlled (fun n i => iteratedDeriv j (v n) (x i))
      (fun i => iteratedDeriv j w (x i)) := by
  obtain ⟨B,hB⟩ := hK.exists_bound_of_continuousOn
    (analytic_jet (hv j).limit j).continuousOn
  exact of_rate hx ((hv j).bound j le_rfl) (B:=B)
    (fun y hy => by simpa only [Real.norm_eq_abs] using hB y hy)

variable {F : ι → ℝ → ℝ}
theorem outer
    (hf : ∀ i, AnalyticOnNhd ℝ (F i) (Icc a b))
    (hb : ∀ j : ℕ, ∃ B > (0:ℝ), ∀ i, ∀ y ∈ Icc a b, |iteratedDeriv j (F i) y| ≤ B)
    (hv : ∀ᶠ n in atTop, ∀ i, v n (x i) ∈ Icc a b)
    (hw : ∀ i, w (x i) ∈ Icc a b)
    (h : Controlled (fun n i => v n (x i)) (fun i => w (x i))) (j : ℕ) :
    Controlled (fun n i => iteratedDeriv j (F i) (v n (x i)))
      (fun i => iteratedDeriv j (F i) (w (x i))) := by
  obtain ⟨A,hA,ha⟩ := hb j
  obtain ⟨B,hB,he⟩ := hb (j+1)
  obtain ⟨C,hC,hc⟩ := h
  have hm : A ≤ A+B*C := le_add_of_nonneg_right (by positivity)
  refine ⟨A+B*C,by positivity,?_⟩
  filter_upwards [hv,hc] with n hn hd i
  refine ⟨(ha i _ (hn i)).trans hm,(ha i _ (hw i)).trans hm,?_⟩
  have ht := Convex.norm_image_sub_le_of_norm_deriv_le
    (fun y hy => (analytic_jet (hf i) j y hy).differentiableAt)
    (C:=B) (fun y hy => by
      rw [Real.norm_eq_abs,← iteratedDeriv_succ]; exact he i y hy)
    (convex_Icc _ _) (hw i) (hn i)
  rw [Real.norm_eq_abs,Real.norm_eq_abs] at ht
  refine (ht.trans (mul_le_mul_of_nonneg_left (hd i).2.2 hB.le)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hA.le) (by unfold decay; positivity)

theorem comp (hf : ∀ i, AnalyticOnNhd ℝ (F i) (Icc a b))
    (hb : ∀ j : ℕ, ∃ B > (0:ℝ), ∀ i, ∀ y ∈ Icc a b, |iteratedDeriv j (F i) y| ≤ B)
    (hv : ∀ᶠ n in atTop, ∀ i, v n (x i) ∈ Icc a b)
    (hw : ∀ i, w (x i) ∈ Icc a b)
    (h : ∀ j, Controlled (fun n i => iteratedDeriv j (v n) (x i))
      (fun i => iteratedDeriv j w (x i))) (j : ℕ)
    (h₁ : ∀ᶠ n in atTop, ∀ i, ContDiffAt ℝ j (v n) (x i))
    (h₂ : ∀ i, ContDiffAt ℝ j w (x i)) :
    Controlled (fun n i => iteratedDeriv j (F i ∘ v n) (x i))
      (fun i => iteratedDeriv j (F i ∘ w) (x i)) := by
  have h₀ : Controlled (fun n i => v n (x i)) (fun i => w (x i)) := by
    simpa only [iteratedDeriv_zero] using h 0
  have hr (c : OrderedFinpartition j) :=
    (outer hf hb hv hw h₀ c.length).mul
      (prod (Finset.univ : Finset (Fin c.length))
        (F:=fun t n i => iteratedDeriv (c.partSize t) (v n) (x i))
        (G:=fun t i => iteratedDeriv (c.partSize t) w (x i))
        (fun t _ => h (c.partSize t)))
  have H := sum (Finset.univ : Finset (OrderedFinpartition j))
    (F:=fun c n i => iteratedDeriv c.length (F i) (v n (x i)) *
      ∏ t, iteratedDeriv (c.partSize t) (v n) (x i))
    (G:=fun c i => iteratedDeriv c.length (F i) (w (x i)) *
      ∏ t, iteratedDeriv (c.partSize t) w (x i))
    (fun c _ => hr c)
  apply H.congr
  · exact fun i => (iteratedDeriv_comp_eq_sum_orderedFinpartition
      (hf i _ (hw i)).contDiffAt (h₂ i) le_rfl).symm
  filter_upwards [hv,h₁] with n hn hn' i
  exact (iteratedDeriv_comp_eq_sum_orderedFinpartition
    (hf i _ (hn i)).contDiffAt (hn' i) le_rfl).symm

end Controlled

end TetrationEnergy.Single.RealFixed

import TetrationEnergy.Single.RealFixed.QuotientRate
import TetrationEnergy.Single.RealFixed.ForwardJets

/-! The singular logarithm cancels in the difference of the two backward steps. -/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.RealFixed
open Real


open Set Filter Topology Rate
variable {t : ℝ → ℝ} {T : ℕ → ℝ → ℝ} {j : ℕ} {h L : ℝ}

def back (L y : ℝ) := log y / L

theorem back_analytic (hL : 0 < L) {y : ℝ} (hy : 0 < y) : AnalyticAt ℝ (back L) y :=
  (analyticAt_log hy).div analyticAt_const hL.ne'

theorem left_argument (hh : h ∈ Ioo (-2:ℝ) (-1)) : h+1 ∈ Ioc (-1:ℝ) 0 :=
  ⟨by linarith only [hh.1],by linarith only [hh.2]⟩

theorem backward_shift (hL : 0 < L) (hs : HeightSeed t)
    (hc : ∀ x ∈ Icc (-1:ℝ) 0, ContDiffAt ℝ j t x) (hh : h ∈ Ioo (-2:ℝ) (-1)) :
    iteratedDeriv j (heightExtension L t) h =
      iteratedDeriv j (back L) (h+2) + iteratedDeriv j (back L ∘ quotient t) (h+1) := by
  have he : heightExtension L t =ᶠ[𝓝 h] fun z =>
      back L (z+2) + (back L ∘ quotient t) (z+1) := by
    filter_upwards [isOpen_Ioo.eventually_mem hh] with y hy
    rw [heightExtension_backward L hs.neg_one hs.zero (Ioo_subset_Ioc_self hy),
      Function.comp_apply,quotient,back,back,show y+1+1 = y+2 by ring,
      Real.log_div (hs.pos _ (left_argument hy)).ne' (by linarith only [hy.1])]
    ring
  have hu : 0 < h+2 := by linarith only [hh.1]
  have hx := left_argument hh
  have hy : 0 < quotient t (h+1) := div_pos (hs.pos _ hx) (by linarith)
  have hf : ContDiffAt ℝ j (back L ∘ quotient t) (h+1) :=
    (back_analytic hL hy).contDiffAt.comp _ (quotient_smooth (hc _
      (Ioc_subset_Icc_self hx)) hx.1)
  rw [he.iteratedDeriv_eq j,iteratedDeriv_fun_add
    (f:=fun z => back L (z+2)) (g:=fun z => (back L ∘ quotient t) (z+1))
    ((back_analytic hL hu).contDiffAt.comp (f:=fun x => x+2) h (by fun_prop))
    (hf.comp (f:=fun x => x+1) h (by fun_prop))]
  rw [iteratedDeriv_comp_add_const,iteratedDeriv_comp_add_const]

theorem negative_rate (hL : 0 < L) (hs : HeightSeed t)
    (hS : ∀ᶠ n in atTop, HeightSeed (T n)) (ht : AllRates 1 T t (Icc (-1) 0))
    (hp : ∀ y ∈ Icc (-1:ℝ) 0, 0 < deriv t y) (j : ℕ) :
    UniformRate 1 (fun n => iteratedDeriv j (heightExtension L (T n)))
      (iteratedDeriv j (heightExtension L t)) (Ioo (-2) (-1)) := by
  obtain ⟨a,b,ha,hw,hv⟩ := quotient_range hs hS ht hp
  let ι := ↥(Ioc (-1:ℝ) 0)
  let x : ι → ℝ := fun i => i.1
  have hx : ∀ i, x i ∈ Ioc (-1:ℝ) 0 := fun i => i.2
  have hF : AnalyticOnNhd ℝ (back L) (Icc a b) :=
    fun _ hy => back_analytic hL (ha.trans_le hy.1)
  have hb (l : ℕ) : ∃ B > (0:ℝ), ∀ _ : ι, ∀ y ∈ Icc a b, |iteratedDeriv l (back L) y| ≤ B := by
    obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (Controlled.analytic_jet hF l).continuousOn
    refine ⟨|B|+1,by positivity,fun _ y hy => ?_⟩
    exact (show |iteratedDeriv l (back L) y| ≤ B by
      simpa only [Real.norm_eq_abs] using hB y hy).trans
      ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one))
  have hn (l : ℕ) : Controlled
      (fun n i => iteratedDeriv l (quotient (T n)) (x i))
      (fun i => iteratedDeriv l (quotient t) (x i)) := by
    obtain ⟨_,hb⟩ := quotient_bound hs (ht 0).limit l
    exact Controlled.of_rate hx (quotient_rate hs hS ht l) hb
  have hc : ∀ y ∈ Icc (-1:ℝ) 0, ContDiffAt ℝ j t y :=
    fun _ hy => ((ht j).limit _ hy).contDiffAt
  obtain ⟨C,hC,hc'⟩ := Controlled.comp (v:=fun n => quotient (T n)) (w:=quotient t)
    (x:=x) (F:=fun _ => back L) (fun _ => hF) hb
    (hv.mono fun _ hv' i => hv' (hx i)) (fun i => hw (hx i)) hn j
    ((ht j).regular.mono fun _ h' i => quotient_smooth
      (h' _ (Ioc_subset_Icc_self (hx i))) (hx i).1)
    (fun i => quotient_smooth (hc _ (Ioc_subset_Icc_self (hx i))) (hx i).1)
  refine ⟨C,hC,?_⟩
  filter_upwards [hS,(ht j).regular,hc'] with n hn' hd h' y hy
  rw [backward_shift hL hn' hd hy,backward_shift hL hs hc hy,add_sub_add_left_eq_sub]
  exact (h' ⟨_,left_argument hy⟩).2.2

variable (p : Param L)
include p in
theorem Param.all_heights (hs : HeightSeed t) (hS : ∀ᶠ n in atTop, HeightSeed (T n))
    (ht : AllRates 1 T t (Icc (-1) 0)) (hp : ∀ y ∈ Icc (-1:ℝ) 0, 0 < deriv t y)
    (hd : ∀ x ∈ Ioi (-2:ℝ), ContDiffAt ℝ j (heightExtension L t) x)
    (hD : ∀ᶠ n in atTop, ∀ x ∈ Ioi (-2:ℝ), ContDiffAt ℝ j (heightExtension L (T n)) x) :
    UniformRate 1 (fun n => iteratedDeriv j (heightExtension L (T n)))
      (iteratedDeriv j (heightExtension L t)) (Ioi (-2)) := by
  obtain ⟨A,hA,ha⟩ := negative_rate p.Lpos hs hS ht hp j
  obtain ⟨B,hB,hb⟩ := p.positive_rate hs hS ht hd hD
  refine ⟨A+B,by positivity,?_⟩
  filter_upwards [ha,hb] with n h₁ h₂ y hy
  have he : 0 ≤ decay 1 n := by unfold decay; positivity
  rw [add_mul]
  rcases lt_or_ge y (-1) with hl|hr
  · exact (h₁ y ⟨hy,hl⟩).trans (le_add_of_nonneg_right (mul_nonneg hB.le he))
  exact (h₂ y hr).trans (le_add_of_nonneg_left (mul_nonneg hA.le he))

end TetrationEnergy.Single.RealFixed

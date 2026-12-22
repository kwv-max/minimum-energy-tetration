import TetrationEnergy.Single.RealFixed.Composition
import TetrationEnergy.Single.RealFixed.Quotient

/-! Uniform derivative estimates after canceling the common simple zero of the inverse seeds. -/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.RealFixed
open Real


open Set Filter Rate
variable {t : ℝ → ℝ} {T : ℕ → ℝ → ℝ} {j : ℕ} {x : ℝ}

theorem quotient_smooth (hc : ContDiffAt ℝ j t x) (hx : -1 < x) :
    ContDiffAt ℝ j (quotient t) x :=
  hc.div (by fun_prop) (by linarith)

theorem quotient_rate (hs : HeightSeed t) (hS : ∀ᶠ n in atTop, HeightSeed (T n))
    (ht : AllRates 1 T t (Icc (-1) 0)) (r : ℕ) :
    UniformRate 1 (fun n => iteratedDeriv r (quotient (T n)))
      (iteratedDeriv r (quotient t)) (Ioc (-1) 0) := by
  obtain ⟨C,hC,hb⟩ := (ht (r+1)).bound _ le_rfl
  refine ⟨C,hC,?_⟩
  filter_upwards [hS,hb,(ht (r+1)).regular] with n hn h h' y hy
  let d := fun u => T n u - t u
  have he : quotient d = fun z => quotient (T n) z - quotient t z := by
    ext z
    unfold quotient d; rw [sub_div]
  have hc : ∀ u ∈ Icc (-1:ℝ) 0, ContDiffAt ℝ (↑(r+1) : WithTop ℕ∞) d u :=
    fun u hu => (h' u hu).sub ((ht 0).limit u hu).contDiffAt
  obtain ⟨z,hz,hd⟩ := quotient_mean (t:=d) (by simp [d,hn.neg_one,hs.neg_one]) hc hy
  have hy' := Ioc_subset_Icc_self hy
  rw [he,iteratedDeriv_fun_sub (quotient_smooth
    ((h' y hy').of_le (by exact_mod_cast Nat.le_succ r)) hy.1)
    (quotient_smooth ((ht 0).limit y hy').contDiffAt hy.1)] at hd
  unfold d at hd
  rw [iteratedDeriv_fun_sub (h' z hz) ((ht 0).limit z hz).contDiffAt] at hd
  rw [hd,abs_div,abs_of_pos (by positivity : 0 < (r:ℝ)+1)]
  exact (div_le_self (abs_nonneg _) (by simp)).trans (h _ hz)

theorem quotient_bound (hs : HeightSeed t) (ha : AnalyticOnNhd ℝ t (Icc (-1) 0))
    (j : ℕ) : ∃ B, ∀ x ∈ Ioc (-1:ℝ) 0, |iteratedDeriv j (quotient t) x| ≤ B := by
  obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (Controlled.analytic_jet ha (j+1)).continuousOn
  refine ⟨B,fun x hx => ?_⟩
  obtain ⟨y,hy,he⟩ := quotient_mean (j:=j) hs.neg_one
    (fun _ hz => (ha _ hz).contDiffAt) hx
  rw [he,abs_div,abs_of_pos (by positivity : 0 < (j:ℝ)+1)]
  exact (div_le_self (abs_nonneg _) (by simp)).trans (by
    simpa only [Real.norm_eq_abs] using hB y hy)

theorem quotient_range (hs : HeightSeed t) (hS : ∀ᶠ n in atTop, HeightSeed (T n))
    (ht : AllRates 1 T t (Icc (-1) 0)) (hp : ∀ y ∈ Icc (-1:ℝ) 0, 0 < deriv t y) :
    ∃ a b : ℝ, 0 < a ∧ MapsTo (quotient t) (Ioc (-1) 0) (Icc a b) ∧
      ∀ᶠ n in atTop, MapsTo (quotient (T n)) (Ioc (-1) 0) (Icc a b) := by
  have ha := (ht 0).limit
  obtain ⟨z,hz,hmin⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr (by norm_num : (-1:ℝ) ≤ 0)) ha.deriv.continuousOn
  obtain ⟨B,hB⟩ := quotient_bound hs ha 0
  simp only [iteratedDeriv_zero] at hB
  have hl (y : ℝ) (hy : y ∈ Ioc (-1:ℝ) 0) : deriv t z ≤ quotient t y := by
    obtain ⟨w,hw,he⟩ := quotient_mean (j:=0) hs.neg_one
      (fun _ hx => (ha _ hx).contDiffAt) hy
    simp at he
    exact (hmin hw).trans_eq he.symm
  have he := hp z hz
  refine ⟨deriv t z/2,B+deriv t z,half_pos he,
    fun y hy => ⟨(half_le_self he.le).trans (hl y hy),
      ((le_abs_self _).trans (hB y hy)).trans (le_add_of_nonneg_right he.le)⟩,?_⟩
  have ht' : TendstoUniformlyOn (fun n => quotient (T n)) (quotient t) atTop (Ioc (-1) 0) := by
    simpa only [iteratedDeriv_zero] using (quotient_rate hs hS ht 0).tendsto zero_lt_one
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp ht' _ (half_pos he)] with n hn y hy
  have h := hn y hy
  rw [Real.dist_eq,abs_lt] at h
  exact ⟨by linarith only [h.2,hl y hy],
    by linarith only [h.1,(le_abs_self _).trans (hB y hy),he]⟩

end TetrationEnergy.Single.RealFixed

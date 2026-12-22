import TetrationEnergy.Single.Rate.Height.UniformRules

/-! Derivative estimates with only eventual finite smoothness of the
approximants. The limiting function is analytic near the set. -/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Rate
open Set Filter Topology

variable {s : ℝ} {v t : ℕ → ℝ → ℝ} {w u : ℝ → ℝ} {K H : Set ℝ} {j r : ℕ}

theorem UniformRate.tendsto (h : UniformRate s v w K) (hs : 0 < s) :
    TendstoUniformlyOn v w atTop K := by
  obtain ⟨C,hC,hb⟩ := h
  have ht : Tendsto (fun n => C * decay s n) atTop (𝓝 0) := by
    have hn : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop :=
      by simpa only [Function.comp_def, Nat.cast_add,Nat.cast_one] using
        ((tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1))
    simpa [decay] using ((tendsto_rpow_neg_atTop hs).comp hn).const_mul C
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  filter_upwards [hb,ht.eventually (gt_mem_nhds hε)] with n hn ha x hx
  rw [dist_comm,Real.dist_eq]
  exact (hn x hx).trans_lt ha

structure FiniteRate (s : ℝ) (j : ℕ) (v : ℕ → ℝ → ℝ) (w : ℝ → ℝ) (K : Set ℝ) : Prop where
  pos : 0 < s
  limit : AnalyticOnNhd ℝ w K
  regular : ∀ᶠ n in atTop, ∀ x ∈ K, ContDiffAt ℝ j (v n) x
  bound : ∀ r ≤ j, UniformRate s (fun n => iteratedDeriv r (v n)) (iteratedDeriv r w) K

def AllRates (s : ℝ) (v : ℕ → ℝ → ℝ) (w : ℝ → ℝ) (K : Set ℝ) : Prop :=
  ∀ j, FiniteRate s j v w K

namespace FiniteRate

theorem uniform (h : FiniteRate s j v w K) : UniformRate s v w K := by
  simpa only [iteratedDeriv_zero] using h.bound 0 (Nat.zero_le j)

theorem mono (h : FiniteRate s j v w K) (hr : r ≤ j) : FiniteRate s r v w K :=
  ⟨h.pos,h.limit,h.regular.mono fun _ hv _ hx => (hv _ hx).of_le (by exact_mod_cast hr),
    fun i hi => h.bound i (hi.trans hr)⟩

theorem derivative (h : FiniteRate s (j+1) v w K) :
    FiniteRate s j (fun n => deriv (v n)) (deriv w) K := by
  refine ⟨h.pos,h.limit.deriv,?_,?_⟩
  · filter_upwards [h.regular] with n hn x hx
    have ht := hn x hx
    rw [Nat.cast_succ] at ht
    exact ht.fderiv_right_succ.clm_apply (contDiffAt_const (c := (1:ℝ)))
  intro r hr
  simpa only [iteratedDeriv_succ'] using h.bound (r+1) (Nat.succ_le_succ hr)

theorem zero (hs : 0 < s) (ha : AnalyticOnNhd ℝ w K)
    (hv : ∀ᶠ n in atTop, ∀ x ∈ K, ContDiffAt ℝ (0:ℕ) (v n) x)
    (hr : UniformRate s v w K) : FiniteRate s 0 v w K := by
  refine ⟨hs,ha,hv,fun r h => ?_⟩
  simpa only [Nat.eq_zero_of_le_zero h,iteratedDeriv_zero] using hr

theorem next (ha : AnalyticOnNhd ℝ u K)
    (hc : ∀ᶠ n in atTop, ∀ x ∈ K, ContDiffAt ℝ (j+1 : ℕ) (t n) x)
    (hb : UniformRate s t u K) (hv : FiniteRate s j v w K)
    (he : ∀ x ∈ K, deriv u =ᶠ[𝓝 x] w)
    (hf : ∀ᶠ n in atTop, ∀ x ∈ K, deriv (t n) =ᶠ[𝓝 x] v n) :
    FiniteRate s (j+1) t u K := by
  refine ⟨hv.pos,ha,hc,?_⟩
  rintro (_|r) hr
  · simpa only [iteratedDeriv_zero] using hb
  simp only [iteratedDeriv_succ']
  exact (hv.bound r (Nat.le_of_succ_le_succ hr)).congr
    (fun x hx => ((he x hx).iteratedDeriv_eq r).symm)
    (hf.mono fun _ hn x hx => ((hn x hx).iteratedDeriv_eq r).symm)

theorem const (hs : 0 < s) (ha : AnalyticOnNhd ℝ w K) :
    FiniteRate s j (fun _ => w) w K :=
  ⟨hs,ha,Eventually.of_forall fun _ _ hx => (ha _ hx).contDiffAt,
    fun _ _ => UniformRate.const _⟩

theorem scalars (hs : 0 < s) {c : ℕ → ℝ} {d : ℝ}
    (hb : ∃ C > (0:ℝ), ∀ᶠ n in atTop, |c n - d| ≤ C * decay s n) :
    FiniteRate s j (fun n _ => c n) (fun _ => d) K := by
  refine ⟨hs,fun _ _ => analyticAt_const,Eventually.of_forall fun _ _ _ => contDiffAt_const,?_⟩
  rintro (_|r) _
  · obtain ⟨C,hC,hb⟩ := hb
    simp only [iteratedDeriv_zero]
    exact ⟨C,hC,hb.mono fun _ hn _ _ => hn⟩
  refine ⟨1,one_pos,Eventually.of_forall fun n x _ => ?_⟩
  simp only [iteratedDeriv_const, Nat.succ_ne_zero, if_false, sub_self, abs_zero, decay]
  positivity

end FiniteRate
end TetrationEnergy.Single.Rate

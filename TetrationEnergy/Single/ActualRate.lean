import TetrationEnergy.Single.Rate.UniformNear
import TetrationEnergy.Single.Rate.Representative
import TetrationEnergy.Single.Rate.ExponentBounds
import TetrationEnergy.Single.KneserOriginal
import TetrationEnergy.Single.ComplexKneser

/-!
# Quantitative conclusions in the original order k

Every estimate is uniform on the stated set. The near-minimum estimate
also quantifies over the competitor after the constant and threshold.
-/

set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single
open Set Filter Topology
variable {L M : ℝ} {F : ℕ → ℝ → ℝ}

def AtRate (s : ℝ) (f : ℕ → ℝ → ℝ) (g : ℝ → ℝ) (K : Set ℝ) : Prop :=
  ∃ C > (0:ℝ), ∀ᶠ k in atTop, ∀ x ∈ K, |f k x - g x| ≤ C * (k:ℝ)^(-s)

theorem eventually_order {p : ℕ → Prop} (h : ∀ᶠ n in atTop, p (n+1)) :
    ∀ᶠ k in atTop, p k := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 h
  filter_upwards [eventually_ge_atTop (N+1)] with k hk
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
  exact hN n (by omega)

theorem AtRate.of_succ {s : ℝ} {g : ℝ → ℝ} {K : Set ℝ}
    (h : Rate.UniformRate s (fun n => F (n+1)) g K) : AtRate s F g K := by
  obtain ⟨C,hC,hb⟩ := h
  refine ⟨C,hC,eventually_order ?_⟩
  simpa only [Rate.decay,Nat.cast_add,Nat.cast_one] using hb

theorem AtRate.uniform {s : ℝ} {g : ℝ → ℝ} {K : Set ℝ}
    (h : AtRate s F g K) (hs : 0 < s) : TendstoUniformlyOn F g atTop K := by
  obtain ⟨C,hC,hb⟩ := h
  have ht : Tendsto (fun k : ℕ => C*(k:ℝ)^(-s)) atTop (𝓝 0) := by
    simpa using ((tendsto_rpow_neg_atTop hs).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul C
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  filter_upwards [hb,ht.eventually (gt_mem_nhds hε)] with k hk ha x hx
  rw [dist_comm,Real.dist_eq]
  exact (hk _ hx).trans_lt ha

variable (hl : L = Real.log 2 ∨ L = 1)
include hl

theorem original_near_rate (hM : 0 ≤ M) (j : ℕ) :
    ∃ C > (0:ℝ), ∀ᶠ k in atTop, ∀ f : ℝ → ℝ,
      AdmissibleFunction (k-1) L f →
      derivativeEnergy (k-1) f ≤ M * derivativeEnergy (k-1) (minimumAt L k) →
      ∀ x ∈ Icc (0:ℝ) 1, |iteratedDerivWithin j f (Icc 0 1) x -
        iteratedDerivWithin j (kneserSpeed L) (Icc 0 1) x| ≤ C * (k:ℝ)^(-Rate.exponent L) := by
  obtain ⟨C,hC,hb⟩ := Rate.uniform_near hl hM j
  refine ⟨C,hC,eventually_order ?_⟩
  simpa only [minimumAt,Nat.add_sub_cancel,Rate.decay,Nat.cast_add,Nat.cast_one] using hb

variable (hf : ∀ᶠ k in atTop, MinimizingFunction (k-1) L (F k))
include hf

omit hl in
theorem minimizing_succ : ∀ᶠ n in atTop, MinimizingFunction n L (F (n+1)) :=
  (tendsto_add_atTop_nat 1).eventually hf

theorem original_height_smooth : ∀ᶠ k in atTop,
    HeightSolution L (heightExtension L (recoveredInverse (F k))) ∧
    ContDiffOn ℝ k (heightExtension L (recoveredInverse (F k))) (Ioi (-2)) := by
  have hm := minimizing_succ hf
  exact eventually_order ((Rate.representative_height_solution hl hm).and
    (Rate.representative_height_contDiff hl hm))

theorem original_speed_rate (j : ℕ) :
    AtRate (Rate.exponent L) (fun k => iteratedDerivWithin j (F k) (Icc 0 1))
      (iteratedDerivWithin j (kneserSpeed L) (Icc 0 1)) (Icc 0 1) :=
  AtRate.of_succ (Rate.representative_speed_rate hl (minimizing_succ hf) j)

theorem original_abel_rate (j : ℕ) :
    AtRate (Rate.exponent L) (fun k => iteratedDerivWithin j (recoveredAbel (F k)) (Icc 0 1))
      (iteratedDerivWithin j (kneser L) (Icc 0 1)) (Icc 0 1) :=
  AtRate.of_succ (Rate.representative_abel_rate hl (minimizing_succ hf) j)

theorem original_inverse_rate (j : ℕ) :
    AtRate (Rate.exponent L) (fun k => iteratedDerivWithin j (recoveredInverse (F k)) (Icc (-1) 0))
      (iteratedDerivWithin j (kneserInverse L) (Icc (-1) 0)) (Icc (-1) 0) :=
  AtRate.of_succ (Rate.representative_inverse_rate hl (minimizing_succ hf) j)

theorem original_height_rate (j : ℕ) {K : Set ℝ} (hK : IsCompact K) (hs : K ⊆ Ioi (-2)) :
    AtRate (Rate.exponent L) (fun k => iteratedDeriv j
      (heightExtension L (recoveredInverse (F k))))
      (iteratedDeriv j (heightExtension L (kneserInverse L))) K :=
  AtRate.of_succ (Rate.representative_height_rate hl (minimizing_succ hf) j hK hs)

theorem original_complex_trace_rate (j : ℕ) {K : Set ℝ} (hK : IsCompact K) (hs : K ⊆ Ioi (-2)) :
    AtRate (Rate.exponent L) (fun k => iteratedDeriv j
      (heightExtension L (recoveredInverse (F k))))
      (iteratedDeriv j (fun x : ℝ => (kneserTower L x).re)) K := by
  obtain ⟨C,hC,hb⟩ := original_height_rate hl hf j hK hs
  refine ⟨C,hC,?_⟩
  filter_upwards [hb] with k hk x hx
  have he : (fun t : ℝ => (kneserTower L t).re) =ᶠ[𝓝 x]
      heightExtension L (kneserInverse L) := by
    filter_upwards [isOpen_Ioi.eventually_mem (hs hx)] with y hy
    rw [kneserTower_real hl hy,Complex.ofReal_re]
  rw [he.iteratedDeriv_eq j]
  exact hk _ hx

end TetrationEnergy.Single

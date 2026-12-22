import TetrationEnergy.Single.Rate.Height.SmoothRate
import Mathlib.Topology.Algebra.MetricSpace.Lipschitz
import Mathlib.Topology.MetricSpace.Thickening

/-! Uniform error estimates for pointwise sums, products and composition.
For composition, only a compact neighborhood of the limiting image needs
a Lipschitz bound, so the outer domain may be unbounded or disconnected. -/

set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Rate.UniformRate
open Set Filter Topology Metric

variable {s : ℝ} {v t : ℕ → ℝ → ℝ} {w u : ℝ → ℝ} {K H : Set ℝ}

theorem add (hv : UniformRate s v w K) (ht : UniformRate s t u K) :
    UniformRate s (fun n x => v n x + t n x) (fun x => w x + u x) K := by
  obtain ⟨A,hA,ha⟩ := hv
  obtain ⟨B,hB,hb⟩ := ht
  refine ⟨A+B,add_pos hA hB,?_⟩
  filter_upwards [ha,hb] with n h₁ h₂ x hx
  rw [add_sub_add_comm, add_mul]
  exact (abs_add_le _ _).trans (add_le_add (h₁ x hx) (h₂ x hx))

theorem mul (hv : UniformRate s v w K) (ht : UniformRate s t u K)
    (hK : IsCompact K) (hw : ContinuousOn w K) (hu : ContinuousOn u K)
    (hv' : TendstoUniformlyOn v w atTop K) :
    UniformRate s (fun n x => v n x * t n x) (fun x => w x * u x) K := by
  obtain ⟨A,hA,ha⟩ := hv
  obtain ⟨B,hB,hb⟩ := ht
  obtain ⟨M,hM⟩ := hK.exists_bound_of_continuousOn hw
  obtain ⟨N,hN⟩ := hK.exists_bound_of_continuousOn hu
  refine ⟨(1+|M|)*B + A*|N|, by positivity, ?_⟩
  filter_upwards [ha,hb,Metric.tendstoUniformlyOn_iff.mp hv' 1 zero_lt_one] with n h₁ h₂ hn x hx
  have hvx : |v n x| ≤ 1 + |M| := by
    have h := hn x hx
    rw [dist_comm, dist_eq_norm] at h
    exact (norm_le_norm_sub_add (v n x) (w x)).trans
      (add_le_add h.le ((hM x hx).trans (le_abs_self _)))
  have hux : |u x| ≤ |N| := (hN x hx).trans (le_abs_self _)
  refine (abs_sub_le _ (v n x * u x) _).trans ?_
  rw [← mul_sub, ← sub_mul, abs_mul, abs_mul]
  refine (add_le_add (mul_le_mul hvx (h₂ x hx) (abs_nonneg _) (by positivity))
    (mul_le_mul (h₁ x hx) hux (abs_nonneg _) (by unfold decay; positivity))).trans_eq ?_
  ring

/-- The compact image lies in the open analytic locus. A small closed
thickening stays in that locus and eventually contains every moving image. -/
theorem comp (hv : UniformRate s v w H) (ht : UniformRate s t u K)
    (hK : IsCompact K) (hw : AnalyticOnNhd ℝ w H) (hu : ContinuousOn u K)
    (hm : MapsTo u K H) (hn : ∀ᶠ n in atTop, MapsTo (t n) K H)
    (ht' : TendstoUniformlyOn t u atTop K) :
    UniformRate s (fun n x => v n (t n x)) (fun x => w (u x)) K := by
  have hI := hK.image_of_continuousOn hu
  obtain ⟨r,hr,hsub⟩ := hI.exists_cthickening_subset_open (isOpen_analyticAt ℝ w)
    (fun y hy => hw y (hm.image_subset hy))
  have hloc : LocallyLipschitzOn (cthickening r (u '' K)) w := by
    intro y hy
    have ha : AnalyticAt ℝ w y := hsub hy
    obtain ⟨C,E,hE,he⟩ := ha.hasStrictFDerivAt.exists_lipschitzOnWith
    exact ⟨C,E,mem_nhdsWithin_of_mem_nhds hE,he⟩
  obtain ⟨C,hC⟩ := hloc.exists_lipschitzOnWith_of_compact hI.cthickening
  obtain ⟨A,hA,ha⟩ := hv
  obtain ⟨B,hB,hb⟩ := ht
  refine ⟨A+C*B, by positivity, ?_⟩
  filter_upwards [ha,hb,hn,Metric.tendstoUniformlyOn_iff.mp ht' r hr] with n h₁ h₂ htK hnear x hx
  have hy : u x ∈ u '' K := mem_image_of_mem _ hx
  have hz : t n x ∈ cthickening r (u '' K) :=
    mem_cthickening_of_dist_le _ _ _ _ hy ((dist_comm _ _).trans_le (hnear x hx).le)
  have he := lipschitzOnWith_iff_norm_sub_le.mp hC hz (self_subset_cthickening _ hy)
  simp only [Real.norm_eq_abs] at he
  refine (abs_sub_le _ (w (t n x)) _).trans ?_
  rw [add_mul, mul_assoc]
  exact add_le_add (h₁ _ (htK hx)) (he.trans (mul_le_mul_of_nonneg_left (h₂ x hx) C.2))

end TetrationEnergy.Single.Rate.UniformRate

import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Topology.MetricSpace.ProperSpace.Lemmas
import Mathlib.Topology.UniformSpace.UniformApproximation

/-!
# Montel compactness for growing domains

Fixing an ultrafilter makes the pointwise limit simultaneous on all
disks. The Schwarz estimate is uniform on a small disk from some index
onward. It gives local uniform convergence there, so the limit is
holomorphic even when the domains vary with the index.
-/

set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Rate
open Set Filter Topology Metric

variable {ι : Type*} {l : Filter ι} {F : ι → ℂ → ℂ} {f : ℂ → ℂ} {U : Set ℂ}

private theorem ultrafilter_pointwise (p : Ultrafilter ι) (F : ι → ℂ → ℂ)
    {z : ℂ} {C : ℝ} (hb : ∀ᶠ i in (p : Filter ι), ‖F i z‖ ≤ C) :
    Tendsto (fun i => F i z) (p : Filter ι) (𝓝 (limUnder (p : Filter ι) (fun i => F i z))) := by
  have hm : closedBall (0:ℂ) C ∈ p.map (fun i => F i z) :=
    hb.mono fun _ hi => mem_closedBall_zero_iff.mpr hi
  obtain ⟨w,_,hw⟩ := (isCompact_closedBall _ _).ultrafilter_le_nhds' _ hm
  have ht : Tendsto (fun i => F i z) (p : Filter ι) (𝓝 w) := hw
  rwa [ht.limUnder_eq]

/-- The uniform bound and holomorphy are only needed eventually on
some neighborhood of each fixed point. -/
def LocalNormal (l : Filter ι) (F : ι → ℂ → ℂ) (U : Set ℂ) : Prop :=
  ∀ z ∈ U, ∃ r C : ℝ, 0 < r ∧ ball z r ⊆ U ∧
    ∀ᶠ i in l, DifferentiableOn ℂ (F i) (ball z r) ∧ ∀ w ∈ ball z r, ‖F i w‖ ≤ C

theorem LocalNormal.locally_uniform [l.NeBot] (hn : LocalNormal l F U)
    (ht : ∀ z ∈ U, Tendsto (fun i => F i z) l (𝓝 (f z))) :
    TendstoLocallyUniformlyOn F f l U := by
  apply Metric.tendstoLocallyUniformlyOn_iff.mpr
  intro ε hε z hz
  obtain ⟨r,C,hr,hsub,hb⟩ := hn z hz
  let K := (C+C)/r
  have hl : ∀ᶠ i in l, ∀ w ∈ ball z r, dist (F i w) (F i z) ≤ K * dist w z := by
    filter_upwards [hb] with i hi
    have hm : MapsTo (F i) (ball z r) (closedBall (F i z) (C+C)) := by
      intro w hw
      rw [mem_closedBall,dist_eq_norm_sub]
      exact (norm_sub_le _ _).trans (add_le_add (hi.2 w hw) (hi.2 z (mem_ball_self hr)))
    exact fun _ hw => Complex.dist_le_div_mul_dist_of_mapsTo_ball hi.1 hm hw
  have hf (w : ℂ) (hw : w ∈ ball z r) : dist (f w) (f z) ≤ K * dist w z :=
    le_of_tendsto ((ht w (hsub hw)).dist (ht z hz)) (hl.mono fun _ hi => hi w hw)
  have hd : Tendsto (fun w => K * dist w z) (𝓝 z) (𝓝 0) := by
    simpa using ((continuous_id.dist (continuous_const (y := z))).tendsto z).const_mul K
  have he : 0 < ε/3 := by positivity
  refine ⟨ball z r ∩ {w | K * dist w z < ε/3},mem_nhdsWithin_of_mem_nhds
    (inter_mem (ball_mem_nhds _ hr) (hd.eventually (gt_mem_nhds he))),?_⟩
  filter_upwards [hl,Metric.tendsto_nhds.mp (ht z hz) _ he] with i hi hi' w hw
  have ht₁ : K * dist w z < ε/3 := hw.2
  have ht₂ := hf w hw.1
  have ht₃ := hi w hw.1
  linarith only [ht₁,ht₂,ht₃,hi',dist_triangle (f w) (f z) (F i w),
    dist_triangle (f z) (F i z) (F i w),dist_comm (F i z) (f z),dist_comm (F i w) (F i z)]

theorem LocalNormal.analytic [l.NeBot] (hn : LocalNormal l F U)
    (ht : TendstoLocallyUniformlyOn F f l U) : AnalyticOnNhd ℂ f U := by
  intro z hz
  obtain ⟨r,_,hr,hsub,hb⟩ := hn z hz
  exact ((ht.mono hsub).differentiableOn (hb.mono fun _ h => h.1) isOpen_ball).analyticAt
    (ball_mem_nhds z hr)

theorem montel_ultrafilter {p : Ultrafilter ι} (hn : LocalNormal (p : Filter ι) F U) :
    ∃ f : ℂ → ℂ, AnalyticOnNhd ℂ f U ∧ TendstoLocallyUniformlyOn F f (p : Filter ι) U := by
  let f := fun z => limUnder (p : Filter ι) (fun i => F i z)
  have ht : TendstoLocallyUniformlyOn F f (p : Filter ι) U := by
    apply hn.locally_uniform
    intro z hz
    obtain ⟨r,C,hr,_,hb⟩ := hn z hz
    exact ultrafilter_pointwise p F (C := C) (hb.mono fun _ hi => hi.2 z (mem_ball_self hr))
  exact ⟨f,hn.analytic ht,ht⟩

end TetrationEnergy.Single.Rate

import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Topology.MetricSpace.Equicontinuity
import Mathlib.Topology.MetricSpace.ProperSpace.Lemmas
import Mathlib.Topology.UniformSpace.Ascoli

/-!
A normal-family argument for the two disk coordinates in §4 of Welding.
Schwarz's lemma supplies equicontinuity on an arbitrary open set.
Its higher-order version makes the difference of the disk fields tend
locally uniformly to zero along the entire sequence.
-/
noncomputable section
namespace TetrationEnergy.Single
open Set Filter Topology Metric Asymptotics

variable {F G : ℕ → ℂ → ℂ} {U : Set ℂ}

/-- One bound per compact set, uniform in the sequence index. -/
def BoundedOnCompacts (F : ℕ → ℂ → ℂ) (U : Set ℂ) : Prop :=
  ∀ K ⊆ U, IsCompact K → ∃ B : ℝ, ∀ n, ∀ z ∈ K, ‖F n z‖ ≤ B

theorem equicontinuous_of_boundedOnCompacts (hU : IsOpen U)
    (hF : ∀ n, DifferentiableOn ℂ (F n) U) (hB : BoundedOnCompacts F U) :
    Equicontinuous (fun n (x : U) => F n x) := by
  intro x
  obtain ⟨r, hr, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hU.mem_nhds x.2)
  obtain ⟨B, hbound⟩ := hB _ hsub (isCompact_closedBall _ _)
  have hs : ball (x : ℂ) r ⊆ U := ball_subset_closedBall.trans hsub
  have hm (n : ℕ) : MapsTo (F n) (ball (x : ℂ) r) (closedBall (F n x) (B + B)) := by
    intro y hy
    rw [mem_closedBall, dist_eq_norm_sub]
    exact (norm_sub_le _ _).trans (add_le_add (hbound n y (ball_subset_closedBall hy))
      (hbound n x (mem_closedBall_self hr.le)))
  refine Metric.equicontinuousAt_iff_right.mpr ?_
  intro ε hε
  have ht : Tendsto (fun y : U => (B + B) / r * dist y x) (𝓝 x) (𝓝 0) := by
    simpa using ((continuous_id.dist (continuous_const (y := x))).tendsto x).const_mul ((B + B) / r)
  filter_upwards [ball_mem_nhds x hr, ht.eventually (gt_mem_nhds hε)] with y hy hlt n
  rw [dist_comm]
  exact (Complex.dist_le_div_mul_dist_of_mapsTo_ball ((hF n).mono hs) (hm n)
    (show (y : ℂ) ∈ ball (x : ℂ) r from hy)).trans_lt hlt

/-- Montel's extraction theorem with compact-open convergence. -/
theorem montel_subseq (hU : IsOpen U)
    (hF : ∀ n, DifferentiableOn ℂ (F n) U) (hB : BoundedOnCompacts F U) :
    ∃ (ψ : ℕ → ℕ) (f : ℂ → ℂ), StrictMono ψ ∧ DifferentiableOn ℂ f U ∧
      TendstoLocallyUniformlyOn (fun j => F (ψ j)) f atTop U := by
  classical
  letI : LocallyCompactSpace U := hU.locallyCompactSpace
  letI : T2Space (UniformOnFun U ℂ {K | IsCompact K}) :=
    UniformOnFun.t2Space_of_covering (eq_univ_iff_forall.mpr fun x =>
      mem_sUnion_of_mem (mem_singleton x) isCompact_singleton)
  let H : ℕ → C(U, ℂ) := fun n => ⟨_, (hF n).continuousOn.restrict⟩
  have hcompact : IsCompact (closure (range H)) := by
    refine ArzelaAscoli.isCompact_closure_of_isClosedEmbedding
      (F := ContinuousMap.toFun) (𝔖 := {K | IsCompact K}) (fun _ h => h)
      ContinuousMap.isUniformEmbedding_toUniformOnFunIsCompact.isClosedEmbedding ?_ ?_
    · intro K _
      suffices h : Equicontinuous (ContinuousMap.toFun ∘ ((↑) : range H → C(U, ℂ))) from
        h.equicontinuousOn K
      intro x
      rw [Metric.equicontinuousAt_iff_right]
      intro ε hε
      filter_upwards [Metric.equicontinuousAt_iff_right.mp
        (equicontinuous_of_boundedOnCompacts hU hF hB x) ε hε] with y hy i
      rcases i with ⟨_, n, rfl⟩
      exact hy n
    · intro K _ x _
      obtain ⟨B, hb⟩ := hB {x.val} (singleton_subset_iff.mpr x.2) isCompact_singleton
      refine ⟨closedBall 0 B, isCompact_closedBall _ _, ?_⟩
      rintro _ ⟨n, rfl⟩
      exact mem_closedBall_zero_iff.mpr (hb n x (mem_singleton _))
  obtain ⟨g, _, ψ, hψ, ht⟩ := hcompact.tendsto_subseq (x := H)
    (fun n => subset_closure (mem_range_self n))
  let f : ℂ → ℂ := fun z => if hz : z ∈ U then g ⟨z, hz⟩ else 0
  have he : f ∘ ((↑) : U → ℂ) = g := by
    funext x
    simp [f, x.property]
  have hu : TendstoLocallyUniformlyOn (fun j => F (ψ j)) f atTop U := by
    rw [tendstoLocallyUniformlyOn_iff_tendstoLocallyUniformly_comp_coe, he]
    exact ContinuousMap.tendsto_iff_tendstoLocallyUniformly.mp ht
  exact ⟨ψ, f, hψ, hu.differentiableOn (Eventually.of_forall (fun _ => hF _)) hU, hu⟩

/-- Bounds valid only eventually suffice, even with a cutoff depending on the compact set. -/
theorem BoundedOnCompacts.of_eventually (hF : ∀ n, ContinuousOn (F n) U)
    (hB : ∀ K ⊆ U, IsCompact K → ∃ B : ℝ, ∀ᶠ n in atTop, ∀ z ∈ K, ‖F n z‖ ≤ B) :
    BoundedOnCompacts F U := by
  intro K hKU hK
  obtain ⟨B, he⟩ := hB K hKU hK
  obtain ⟨N, hN⟩ := eventually_atTop.1 he
  choose R hR using fun n => hK.exists_bound_of_continuousOn ((hF n).mono hKU)
  obtain ⟨C, hC⟩ := ((Set.finite_lt_nat N).image R).bddAbove
  refine ⟨max C B, fun n z hz => ?_⟩
  rcases lt_or_ge n N with hn | hn
  · exact le_max_of_le_left ((hR n z hz).trans (hC (mem_image_of_mem R hn)))
  · exact le_max_of_le_right (hN n hn z hz)

/-- The higher-order Schwarz estimate with the hypothesis stated as an order of vanishing. -/
theorem norm_le_of_analyticOrderAt {f : ℂ → ℂ} {R B : ℝ} {m : ℕ} {z : ℂ}
    (hd : DifferentiableOn ℂ f (ball 0 R)) (hb : ∀ w ∈ ball (0 : ℂ) R, ‖f w‖ ≤ B)
    (ho : ↑(m+1 : ℕ) ≤ analyticOrderAt f 0) (hz : z ∈ ball (0 : ℂ) R) :
    ‖f z‖ ≤ B * (‖z‖ / R) ^ (m+1) := by
  have hR := nonempty_ball.mp ⟨_, hz⟩
  obtain ⟨g, hg, he⟩ := (natCast_le_analyticOrderAt (hd.analyticAt (ball_mem_nhds _ hR))).mp ho
  have h0 : f 0 = 0 := by simpa using he.self_of_nhds
  have hl : (fun w => f w - f 0) =o[𝓝 0] (fun w => ‖w - 0‖ ^ m) := by
    have hp := (isLittleO_pow_pow (𝕜 := ℂ) (Nat.lt_succ_self m)).mul_isBigO
      (hg.continuousAt.tendsto.isBigO_one ℂ)
    refine hp.norm_right.congr' ?_ ?_
    · filter_upwards [he] with w hw
      simp [hw, h0]
    · filter_upwards with w
      simp
  have hm : MapsTo f (ball 0 R) (closedBall (f 0) B) := by
    rw [h0]
    exact fun w hw => mem_closedBall_zero_iff.mpr (hb w hw)
  simpa [h0] using Complex.dist_le_mul_div_pow_of_mapsTo_ball_of_isLittleO hd hm hl hz

/-- Increasing orders mean eventual domination of each *finite* order.
Using `atTop` in ℕ∞ would instead require eventual infinite order. -/
theorem tendsToZero_of_analyticOrderAt {ρ : ℝ} (hρ : 0 < ρ)
    (hF : ∀ n, DifferentiableOn ℂ (F n) (ball 0 ρ)) (hB : BoundedOnCompacts F (ball 0 ρ))
    (ho : ∀ m : ℕ, ∀ᶠ n in atTop, ↑m ≤ analyticOrderAt (F n) 0) :
    TendstoLocallyUniformlyOn F (fun _ => 0) atTop (ball 0 ρ) := by
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball]
  intro K hsub hK
  obtain ⟨r, ⟨hr, hrρ⟩, hKr⟩ := exists_pos_lt_subset_ball hρ hK.isClosed hsub
  obtain ⟨R, hrR, hRρ⟩ := exists_between hrρ
  have hR := hr.trans hrR
  obtain ⟨B, hb⟩ := hB _ (closedBall_subset_ball hRρ) (isCompact_closedBall _ _)
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hb 0 0 (mem_closedBall_self hR.le))
  have ht : Tendsto (fun m : ℕ => B * (r / R) ^ (m+1)) atTop (𝓝 0) := by
    have hp := tendsto_pow_atTop_nhds_zero_of_lt_one
      (div_nonneg hr.le hR.le) ((div_lt_one hR).mpr hrR)
    simpa [Function.comp_def] using (hp.comp (tendsto_add_atTop_nat 1)).const_mul B
  refine Metric.tendstoUniformlyOn_iff.mpr ?_
  intro ε hε
  obtain ⟨m, hm⟩ := (ht.eventually (gt_mem_nhds hε)).exists
  filter_upwards [ho (m+1)] with n hn z hz
  rw [dist_zero_left]
  refine (norm_le_of_analyticOrderAt ((hF n).mono (ball_subset_ball hRρ.le))
    (fun w hw => hb n w (ball_subset_closedBall hw)) hn (ball_subset_ball hrR.le (hKr hz))).trans_lt ?_
  apply lt_of_le_of_lt _ hm
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (div_nonneg (norm_nonneg z) hR.le)
    (div_le_div_of_nonneg_right (mem_ball_zero_iff.mp (hKr hz)).le hR.le) _) hB0

/-- Two fields with matching jets have a single holomorphic subsequential limit. -/
theorem montel_common_subseq {ρ : ℝ} (hρ : 0 < ρ)
    (hF : ∀ n, DifferentiableOn ℂ (F n) (ball 0 ρ))
    (hG : ∀ n, DifferentiableOn ℂ (G n) (ball 0 ρ))
    (hB : BoundedOnCompacts F (ball 0 ρ)) (hC : BoundedOnCompacts G (ball 0 ρ))
    (ho : ∀ m : ℕ, ∀ᶠ n in atTop, ↑m ≤ analyticOrderAt (F n - G n) 0) :
    ∃ (ψ : ℕ → ℕ) (f : ℂ → ℂ), StrictMono ψ ∧ DifferentiableOn ℂ f (ball 0 ρ) ∧
      TendstoLocallyUniformlyOn (fun j => F (ψ j)) f atTop (ball 0 ρ) ∧
      TendstoLocallyUniformlyOn (fun j => G (ψ j)) f atTop (ball 0 ρ) := by
  obtain ⟨ψ, f, hψ, hd, ht⟩ := montel_subseq isOpen_ball hF hB
  refine ⟨ψ, f, hψ, hd, ht, ?_⟩
  have hb : BoundedOnCompacts (fun n => F n - G n) (ball 0 ρ) := by
    intro K hKU hK
    obtain ⟨B, hBK⟩ := hB K hKU hK
    obtain ⟨C, hCK⟩ := hC K hKU hK
    exact ⟨B+C, fun n z hz => (norm_sub_le _ _).trans (add_le_add (hBK n z hz) (hCK n z hz))⟩
  have hs := tendsToZero_of_analyticOrderAt hρ (fun n => (hF n).sub (hG n)) hb ho
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball] at ht hs ⊢
  intro K hKU hK
  refine Metric.tendstoUniformlyOn_iff.mpr ?_
  intro ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp (ht K hKU hK) _ (half_pos hε),
    Metric.tendstoUniformlyOn_iff.mp ((hs K hKU hK).seq_tendstoUniformlyOn ψ hψ.tendsto_atTop)
      _ (half_pos hε)] with j h₁ h₂ z hz
  have hh : dist (F (ψ j) z) (G (ψ j) z) < ε / 2 := by
    rw [dist_eq_norm_sub]
    simpa only [dist_zero_left, Pi.sub_apply] using h₂ z hz
  exact (dist_triangle _ _ _).trans_lt ((add_lt_add (h₁ z hz) hh).trans_eq (add_halves ε))

end TetrationEnergy.Single

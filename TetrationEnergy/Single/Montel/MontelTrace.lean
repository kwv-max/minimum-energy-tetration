import TetrationEnergy.Single.ExteriorDisk
import TetrationEnergy.Single.Montel.Montel
import TetrationEnergy.Single.Montel.MontelGrowth

/-!
Normal limits of scaled pullbacks for the actual two endpoint polynomials.
The geometric inputs concern the chart and boundary traces of individual
fields only. No interior estimate, normality or convergence is assumed.
-/
noncomputable section
namespace TetrationEnergy.Single
open Set Filter Topology Metric MeasureTheory Real

variable {L T B N : ℝ} {X f : ℂ → ℂ} {F : ℕ → ℂ → ℂ} {n : ℕ}

/-- Data for the disk chart and the two boundary traces. -/
def DiskTrace (L T : ℝ) (X : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ X (ball 0 1) ∧ X 0 = 0 ∧
    (∀ z ∈ ball (0 : ℂ) 1, deriv X z ≠ 0) ∧
    ∀ n (d : Data n), d.Glued L →
      IntervalIntegrable (traceDensity L T X d) volume 0 (2*π) ∧
      DiskExtension (pull d.A X) ∧ DiskExtension (pull d.B (image L X))

theorem DiskGrowth.scale {c : ℝ} (h : DiskGrowth T N f)
    (hc : 0 ≤ c) (hN : 0 ≤ N) (hb : c * N ≤ B) :
    DiskGrowth T B (fun z => (c : ℂ) * f z) := by
  intro w hw
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hc, mul_pow]
  calc
    _ = c^2 * ((1 - ‖w‖^2) * ‖f w‖^2) := by ring
    _ ≤ c^2 * (N^2 * ‖diskFactor T w‖) := mul_le_mul_of_nonneg_left (h w hw) (sq_nonneg _)
    _ = (c*N)^2 * ‖diskFactor T w‖ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (mul_nonneg hc hN) hb _) (norm_nonneg _)

theorem BoundedOnCompacts.of_growth (hF : ∀ n, DifferentiableOn ℂ (F n) (ball 0 1))
    (hb : ∀ᶠ i in atTop, DiskGrowth T B (F i)) :
    BoundedOnCompacts F (ball 0 1) := by
  apply BoundedOnCompacts.of_eventually (fun n => (hF n).continuousOn)
  intro K hsub hK
  obtain ⟨r, ⟨hr, hr'⟩, hKr⟩ := exists_pos_lt_subset_ball zero_lt_one hK.isClosed hsub
  refine ⟨√(B^2 * 4 / (1-r^2)), ?_⟩
  filter_upwards [hb] with i hi w hw
  exact hi.uniform_bound hr hr' (hKr hw)

theorem DiskGrowth.of_limit (ht : TendstoLocallyUniformlyOn F f atTop (ball 0 1))
    (hb : ∀ᶠ i in atTop, DiskGrowth T B (F i)) : DiskGrowth T B f := by
  intro w hw
  apply le_of_tendsto (((ht.tendsto_at hw).norm.pow 2).const_mul (1 - ‖w‖^2))
  filter_upwards [hb] with i hi
  exact hi w hw

theorem DiskTrace.fields_differentiable (ht : DiskTrace L T X) (hL : 0 < L) (d : Data n) :
    DifferentiableOn ℂ (pull d.A X) (ball 0 1) ∧
    DifferentiableOn ℂ (pull d.B (image L X)) (ball 0 1) := by
  have hx := ht.1
  have hy : DifferentiableOn ℂ (image L X) (ball 0 1) := by unfold image; fun_prop
  have hn (z : ℂ) (hz : z ∈ ball (0 : ℂ) 1) : deriv (image L X) z ≠ 0 := by
    have he := (((hx.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt.const_mul
      (L : ℂ)).cexp).deriv
    unfold image
    rw [he]
    exact mul_ne_zero (Complex.exp_ne_zero _) (mul_ne_zero
      (Complex.ofReal_ne_zero.mpr hL.ne') (ht.2.2.1 z hz))
  have ha : Differentiable ℂ d.A := by unfold Data.A; fun_prop
  have hb : Differentiable ℂ d.B := by unfold Data.B Data.A; fun_prop
  exact ⟨(ha.comp_differentiableOn hx).div (hx.deriv isOpen_ball) ht.2.2.1,
    (hb.comp_differentiableOn hy).div (hy.deriv isOpen_ball) hn⟩

/-- Both fields separately obey the sharp weighted estimate with the same trace gauge. -/
theorem DiskTrace.fields_growth (ht : DiskTrace L T X) (hL : 0 < L)
    (d : Data n) (hg : d.Glued L) :
    DiskGrowth T (traceGauge L T X n d) (pull d.A X) ∧
    DiskGrowth T (traceGauge L T X n d) (pull d.B (image L X)) := by
  obtain ⟨hi, heA, heB⟩ := ht.2.2.2 n d hg
  obtain ⟨hdA, hdB⟩ := ht.fields_differentiable hL d
  constructor
  · apply heA.growth hdA hi
    filter_upwards with t
    exact div_le_div_of_nonneg_right (le_add_of_nonneg_right (sq_nonneg _)) (norm_nonneg _)
  · apply heB.growth hdB hi
    filter_upwards with t
    exact div_le_div_of_nonneg_right (le_add_of_nonneg_left (sq_nonneg _)) (norm_nonneg _)

/-- Scaling the two fields by the same constant preserves their matching jets. -/
theorem DiskTrace.scaled_order (ht : DiskTrace L T X) (hL : 0 < L)
    (d : Data n) (hg : d.Glued L) (c : ℂ) :
    ↑(n+1 : ℕ) ≤ analyticOrderAt
      ((fun z => c * pull d.A X z) - (fun z => c * pull d.B (image L X) z)) 0 := by
  have hm : ball (0 : ℂ) 1 ∈ 𝓝 0 := ball_mem_nhds _ zero_lt_one
  have ho := transported_flat d hL hg (ht.1.analyticAt hm) ht.2.1
    (ht.2.2.1 0 (mem_ball_self zero_lt_one))
  obtain ⟨hdA, hdB⟩ := ht.fields_differentiable hL d
  have ha := (hdB.sub hdA).analyticAt hm
  have he : (fun z => c * pull d.A X z) - (fun z => c * pull d.B (image L X) z) =
      (fun _ => -c) * (pull d.B (image L X) - pull d.A X) := by
    funext z
    simp only [Pi.sub_apply, Pi.mul_apply]
    ring
  rw [he, analyticOrderAt_mul analyticAt_const ha]
  exact ho.trans le_add_self

/-- The common normal limit in §4 of Welding, for arbitrary diverging orders
and positive rescalings as in `CompactLift`. Its growth constant is exactly
the given eventual bound on the scaled trace gauge. -/
theorem montel_trace_subseq (hL : 0 < L) (ht : DiskTrace L T X)
    (φ : ℕ → ℕ) (hφ : Tendsto φ atTop atTop)
    (d : ∀ i, Data (φ i)) (hg : ∀ i, (d i).Glued L)
    (c : ℕ → ℝ) (hp : ∀ i, 0 < c i) (B : ℝ)
    (hb : ∀ᶠ i in atTop, c i * traceGauge L T X (φ i) (d i) ≤ B) :
    ∃ (ψ : ℕ → ℕ) (f : ℂ → ℂ), StrictMono ψ ∧ DifferentiableOn ℂ f (ball 0 1) ∧
      TendstoLocallyUniformlyOn (fun j z => (c (ψ j) : ℂ) * pull (d (ψ j)).A X z)
        f atTop (ball 0 1) ∧
      TendstoLocallyUniformlyOn (fun j z => (c (ψ j) : ℂ) * pull (d (ψ j)).B (image L X) z)
        f atTop (ball 0 1) ∧ DiskGrowth T B f := by
  let F := fun i z => (c i : ℂ) * pull (d i).A X z
  let G := fun i z => (c i : ℂ) * pull (d i).B (image L X) z
  have hF (i : ℕ) : DifferentiableOn ℂ (F i) (ball 0 1) :=
    (differentiableOn_const _).mul (ht.fields_differentiable hL (d i)).1
  have hG (i : ℕ) : DifferentiableOn ℂ (G i) (ball 0 1) :=
    (differentiableOn_const _).mul (ht.fields_differentiable hL (d i)).2
  have he : ∀ᶠ i in atTop, DiskGrowth T B (F i) ∧ DiskGrowth T B (G i) := by
    filter_upwards [hb] with i hi
    obtain ⟨hA, hB⟩ := ht.fields_growth hL (d i) (hg i)
    have hn : 0 ≤ traceGauge L T X (φ i) (d i) := Real.sqrt_nonneg _
    exact ⟨hA.scale (hp i).le hn hi, hB.scale (hp i).le hn hi⟩
  have ho (m : ℕ) : ∀ᶠ i in atTop, ↑m ≤ analyticOrderAt (F i - G i) 0 := by
    filter_upwards [hφ.eventually (eventually_ge_atTop m)] with i hi
    refine le_trans ?_ (ht.scaled_order hL (d i) (hg i) (c i))
    exact ENat.coe_le_coe.mpr (hi.trans (Nat.le_succ _))
  obtain ⟨ψ, f, hψ, hd, hA, hB⟩ := montel_common_subseq zero_lt_one hF hG
    (BoundedOnCompacts.of_growth hF (he.mono fun _ h => h.1))
    (BoundedOnCompacts.of_growth hG (he.mono fun _ h => h.2)) ho
  exact ⟨ψ, f, hψ, hd, hA, hB, DiskGrowth.of_limit hA
    (hψ.tendsto_atTop.eventually (he.mono fun _ h => h.1))⟩

end TetrationEnergy.Single

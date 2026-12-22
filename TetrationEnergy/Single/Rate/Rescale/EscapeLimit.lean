import TetrationEnergy.Single.Rate.Rescale.Weight
import TetrationEnergy.Single.Rate.Estimates.CompactDisk
import TetrationEnergy.Single.Rate.Estimates.CompactPlane
import TetrationEnergy.Single.Rate.Reference.Continuation

/-!
# Limits of normalized escapes

Both disk fields have the same subsequential limit. The transported
field extends over the part of the opposite chart in the tube. This
controls evaluation at moving points tending to an open arc, leaving
only an interior witness or the upper corner.
-/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Rate.Escape
open Set Filter Topology Metric
open scoped ComplexConjugate

variable {L κ T d u δ ν : ℝ} {X U W H S : ℂ → ℂ} {D : ℝ → ℝ}

/-- Near an open arc covered by the opposite chart, the physical limit
controls the moving values even as the disk weight approaches zero. -/
private theorem weighted_chart_zero {C V K : ℂ → ℂ} {P E : ℕ → ℂ → ℂ}
    {w : ℕ → ℂ} {z : ℂ} {p : ℝ} (hp : 1 < p) (hz : z ∈ away T) (hn : z ∉ disk)
    (hw : ∀ i, w i ∈ disk) (hl : Tendsto w atTop (𝓝 z))
    (hc : Strip.Chart T d C) (ho : IsOpen (V '' disk)) (hm : C z ∈ V '' disk)
    (hr : closure (C '' disk ∩ V '' disk) ⊆ tube κ)
    (hk : ContinuousOn K (C '' disk ∪ V '' disk))
    (ht : TendstoLocallyUniformlyOn P K atTop (C '' disk ∪ (V '' disk ∩ tube κ)))
    (he : ∀ i, E i (w i) = P i (C (w i)) / deriv C (w i)) :
    Tendsto (fun i => window T p (w i) * ‖E i (w i)‖) atTop (𝓝 0) := by
  have hκ : C z ∈ tube κ := by
    apply hr
    apply ho.closure_inter
    refine ⟨?_, hm⟩
    exact ((hc.continuous _ hz.1).mono ball_subset_closedBall).mem_closure_image
      (by rw [closure_ball _ one_ne_zero]; exact hz.1)
  have ha := hc.analytic _ hz
  have hg : Tendsto (fun i => C (w i)) atTop
      (𝓝[C '' disk ∪ (V '' disk ∩ tube κ)] (C z)) :=
    tendsto_nhdsWithin_iff.mpr ⟨ha.continuousAt.tendsto.comp hl,
      Eventually.of_forall fun i => Or.inl (mem_image_of_mem _ (hw i))⟩
  have hu := ht.tendsto_comp
    ((hk _ (Or.inr hm)).mono (union_subset_union_right _ inter_subset_left))
    (Or.inr ⟨hm,hκ⟩) hg
  have hd := ha.deriv.continuousAt.tendsto.comp hl
  have h := ((window_zero hp hz hn).comp hl).mul (hu.div hd (hc.nonzero _ hz)).norm
  simpa only [he, Pi.div_apply, Function.comp_apply, zero_mul] using h

variable (e : Escape L κ T ν X S)

/-- Both fields converge along the same subsequence by the common jet
condition and the compact bounds from the weight. -/
theorem common_limit (hx : DiskGeometry T d X) (hL : 0 < L) (hs : Profile L T d X H S) :
    ∃ (ψ : ℕ → ℕ) (f : ℂ → ℂ), StrictMono ψ ∧ AnalyticOnNhd ℂ f disk ∧
      TendstoLocallyUniformlyOn (fun i => e.F (ψ i)) f atTop disk ∧
      TendstoLocallyUniformlyOn (fun i => e.G (ψ i)) f atTop disk := by
  have hF (i : ℕ) : DifferentiableOn ℂ (e.F i) disk :=
    (differentiableOn_const _).mul (fields_differentiable hx hL hs (e.data i)).1
  have hG (i : ℕ) : DifferentiableOn ℂ (e.G i) disk :=
    (differentiableOn_const _).mul (fields_differentiable hx hL hs (e.data i)).2
  have ho (m : ℕ) : ∀ᶠ i in atTop, ↑m ≤ analyticOrderAt (e.F i - e.G i) 0 := by
    filter_upwards [e.grows.eventually (eventually_ge_atTop m)] with i hi
    refine le_trans ?_ (scaled_order hx hL S (e.data i) (e.glued i) (e.c i))
    exact ENat.coe_le_coe.mpr (hi.trans (Nat.le_succ _))
  obtain ⟨ψ,f,hψ,hd,hA,hB⟩ :=
    montel_common_subseq zero_lt_one hF hG e.bounded_first e.bounded_second ho
  exact ⟨ψ,f,hψ,hd.analyticOnNhd isOpen_ball,hA,hB⟩

theorem large_limit {ψ : ℕ → ℕ} {f : ℂ → ℂ} (hψ : Tendsto ψ atTop atTop)
    (hf : ContinuousOn f disk) (ha : TendstoLocallyUniformlyOn (fun i => e.F (ψ i)) f atTop disk)
    (hm : e.limit ∈ disk) : 1/2 ≤ window T (ν-2) e.limit * ‖f e.limit‖ := by
  have hw : Tendsto (e.w ∘ ψ) atTop (𝓝[disk] e.limit) :=
    tendsto_nhdsWithin_iff.mpr ⟨e.converges.comp hψ, Eventually.of_forall fun i => e.mem (ψ i)⟩
  exact ge_of_tendsto (((window_continuous T (ν-2) _ hm).tendsto.comp hw).mul
    (ha.tendsto_comp (hf _ hm) hm hw).norm) (Eventually.of_forall fun i => e.large (ψ i))

private theorem location_of_plane (h : Atlas L κ T d u δ X U W D) (hL : 0 < L)
    (hs : Profile L T d X H S) {ψ : ℕ → ℕ} {K : ℂ → ℂ}
    (hψ : Tendsto ψ atTop atTop) (hk : field L X K)
    (hA : TendstoLocallyUniformlyOn (fun i z => (e.c (ψ i):ℂ)*((e.data (ψ i)).A z - H z))
      K atTop (X '' disk ∪ (image L X '' disk ∩ tube κ)))
    (hB : TendstoLocallyUniformlyOn (fun i z => (e.c (ψ i):ℂ)*((e.data (ψ i)).B z - H z))
      K atTop (image L X '' disk ∪ (X '' disk ∩ tube κ))) :
    e.limit ∈ disk ∨ e.limit = Maps.a T := by
  by_cases hn : e.limit ∈ disk
  · exact Or.inl hn
  right
  have hp : 1 < ν-2 := by linarith only [e.exponent]
  have hw (i : ℕ) : (e.w ∘ ψ) i ∈ disk := e.mem _
  have hl := e.converges.comp hψ
  have ht := h.inside.diskTrace hL
  have hx : Regular X := ⟨ht.1,ht.2.2.1⟩
  have hc : e.limit ∈ corners T := by
    by_contra hnc
    have hz : e.limit ∈ away T := ⟨e.closed,hnc⟩
    rcases other_chart h hz hn with ⟨_,hm⟩ | ⟨_,hm⟩
    · have hz₀ := weighted_chart_zero (E := e.G ∘ ψ) hp hz hn hw hl
        (Strip.rightChart h.inside hL) hx.open_image hm
        (κ := κ) (by rw [inter_comm]; exact h.margin)
        (K := K) (by rw [union_comm]; exact hk.1.continuousOn) hB (by
          intro i
          simp only [Function.comp_apply, G, scaledSecond, second, Pi.sub_apply,
            hs.right (e.mem (ψ i)), pull, sub_div, mul_div_assoc])
      have hbad : (1:ℝ)/4 ≤ 0 := ge_of_tendsto hz₀ (hψ.eventually e.large_second)
      norm_num at hbad
    · have hz₀ := weighted_chart_zero (E := e.F ∘ ψ) hp hz hn hw hl
        (Strip.leftChart h.inside) (hx.exp_image hL).open_image hm
        h.margin hk.1.continuousOn hA (by
          intro i
          simp only [Function.comp_apply, F, scaledFirst, first, Pi.sub_apply,
            hs.left (e.mem (ψ i)), pull, sub_div, mul_div_assoc])
      have hbad : (1:ℝ)/2 ≤ 0 :=
        ge_of_tendsto hz₀ (Eventually.of_forall fun i => e.large (ψ i))
      norm_num at hbad
  rcases hc with he | he
  · exact he
  have hsine := Real.sin_pos_of_pos_of_lt_pi h.inside.angle.1 h.inside.angle.2
  have hu := e.limit_upper
  rw [mem_singleton_iff] at he
  rw [he, circleMap_zero_im, one_mul, Real.sin_neg] at hu
  linarith only [hu, hsine]

/-- A simultaneous disk and physical limit. A witness can escape through
the upper corner only, and an interior witness survives in the limit. -/
theorem extract_limit (h : Atlas L κ T d u δ X U W D) (hL : 0 < L)
    (hs : Profile L T d X H S) :
    ∃ ψ : ℕ → ℕ, ∃ f K : ℂ → ℂ, StrictMono ψ ∧
      TendstoLocallyUniformlyOn (fun i => e.F (ψ i)) f atTop disk ∧
      AnalyticOnNhd ℂ f disk ∧ (∀ z ∈ disk, f (conj z) = conj (f z)) ∧
      field L X K ∧ K 0 = 0 ∧
      (∀ w ∈ disk, K (X w) = f w * deriv X w) ∧
      (∀ w ∈ disk, K (image L X w) = f w * deriv (image L X) w) ∧
      (e.limit ∈ disk → f e.limit ≠ 0) ∧ (e.limit ∈ disk ∨ e.limit = Maps.a T) := by
  have ht := h.inside.diskTrace hL
  have hx : Regular X := ⟨ht.1,ht.2.2.1⟩
  obtain ⟨ψ,f,hψ,hf,hA,hB⟩ := e.common_limit h.inside hL hs
  obtain ⟨K,hk,hl,hr,ha,hb⟩ := plane_field h.radius hL hx hs
    (subset_closure.trans h.margin) (e.grows.comp hψ.tendsto_atTop)
    (v := fun i => e.data (ψ i)) (c := e.c ∘ ψ) (fun i => e.positive (ψ i))
    ((e.tail_bound h.radius).subseq hψ.tendsto_atTop) hA hB
  refine ⟨ψ,f,K,hψ,hA,hf,?_,hk,?_,hl,hr,?_,
    e.location_of_plane h hL hs hψ.tendsto_atTop hk ha hb⟩
  · intro z hz
    have hz' : conj z ∈ disk := by simpa [disk,mem_ball_zero_iff] using hz
    apply tendsto_nhds_unique (hA.tendsto_at hz')
    have hv := Complex.continuous_conj.continuousAt.tendsto.comp (hA.tendsto_at hz)
    simpa only [Function.comp_def, F, scaledFirst, first_conj h.inside hs h.symmetry _ hz,
      map_mul, Complex.conj_ofReal] using hv
  · have hm : (0:ℂ) ∈ X '' disk := ⟨0,mem_ball_self zero_lt_one,h.inside.center⟩
    apply tendsto_nhds_unique (ha.tendsto_at (Or.inl hm))
    simp [Data.A, hs.normalized]
  · intro hm hz
    have hb' := e.large_limit hψ.tendsto_atTop hf.continuousOn hA hm
    norm_num [hz] at hb'

end TetrationEnergy.Single.Rate.Escape

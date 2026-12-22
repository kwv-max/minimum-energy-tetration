import TetrationEnergy.Single.Slit.Represent

/-! Convergence of the representatives at the ends of the lens. Integer
translations do not affect the imaginary part of the Abel coordinate.
Consequently no bound on the real part of the height is needed. -/

set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Slit
open Set Filter Topology Complex Fixed Orbit Metric
open scoped ComplexConjugate

variable {L : ℝ} {A : ℂ → ℂ} {ι : Type*} {l : Filter ι} {f : ι → ℂ}

/-- In the compact lens with the two endpoints restored, only the upper
fixed point can be a cluster point when the imaginary height grows. -/
theorem upper_of_im (q : IsKneserAbel L A) (h : Certificate L)
    (hf : ∀ᶠ i in l, f i ∈ fundamental L)
    (ht : Tendsto (fun i => (A (f i)).im) l atTop) :
    Tendsto f l (𝓝[fundamental L] (P L)) := by
  have hc : IsCompact (closedBall (0 : ℂ) ‖P L‖ ∩ {z : ℂ | m L ≤ z.re}) :=
    (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const continuous_re)
  refine tendsto_nhdsWithin_iff.mpr ⟨hc.tendsto_nhds_of_unique_mapClusterPt
    (hf.mono fun _ hz => ⟨mem_closedBall_zero_iff.mpr hz.2.1,hz.1⟩) ?_,hf⟩
  intro x hx hcl
  obtain ⟨p,hp,hx'⟩ := mapClusterPt_iff_ultrafilter.mp hcl
  have hlim : Tendsto f (p : Filter ι) (𝓝[fundamental L] x) :=
    tendsto_nhdsWithin_iff.mpr ⟨hx',hf.filter_mono hp⟩
  have hu := ht.mono_left hp
  by_contra hne
  have hb : x ≠ conj (P L) := by
    intro he
    rw [he] at hlim
    exact hu.not_tendsto disjoint_atTop_atBot ((q.tendsto_im_lower h).comp hlim)
  have hm : x ∈ fundamental L := ⟨hx.2,mem_closedBall_zero_iff.mp hx.1,hne,hb⟩
  exact not_tendsto_atTop_of_tendsto_nhds
    (continuous_im.continuousAt.tendsto.comp ((q.analytic x hm).continuousAt.tendsto.comp hx')) hu

theorem lower_of_im (q : IsKneserAbel L A) (h : Certificate L)
    (hf : ∀ᶠ i in l, f i ∈ fundamental L)
    (ht : Tendsto (fun i => (A (f i)).im) l atBot) :
    Tendsto f l (𝓝[fundamental L] (conj (P L))) := by
  have hu : Tendsto (fun i => conj (f i)) l (𝓝[fundamental L] (P L)) := by
    apply upper_of_im q h (hf.mono fun _ hi => conj_fundamental hi)
    apply (tendsto_neg_atBot_atTop.comp ht).congr'
    filter_upwards [hf] with i hi
    rw [q.reflect h hi, conj_im]
    rfl
  have hc := conj_fundamental_tendsto L (conj (P L))
  rw [conj_conj] at hc
  simpa only [Function.comp_def,conj_conj] using hc.comp hu

theorem im_basePoint (q : IsKneserAbel L A) (z : ℂ) :
    (A (basePoint L A z)).im = z.im := by
  simpa using (congrArg Complex.im (represents q z).2).symm

theorem basePoint_upper (q : IsKneserAbel L A) (h : Certificate L) :
    Tendsto (basePoint L A) (comap Complex.im atTop) (𝓝[fundamental L] (P L)) := by
  apply upper_of_im q h (Eventually.of_forall fun z => half_fundamental h (represents q z).1)
  exact tendsto_comap.congr fun z => (im_basePoint q z).symm

theorem basePoint_lower (q : IsKneserAbel L A) (h : Certificate L) :
    Tendsto (basePoint L A) (comap Complex.im atBot) (𝓝[fundamental L] (conj (P L))) := by
  apply lower_of_im q h (Eventually.of_forall fun z => half_fundamental h (represents q z).1)
  exact tendsto_comap.congr fun z => (im_basePoint q z).symm

end TetrationEnergy.Single.Slit

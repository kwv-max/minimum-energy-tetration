import TetrationEnergy.Single.Estimates.Plane
import TetrationEnergy.Single.Montel.MontelTrace
import TetrationEnergy.Single.Compact

/-! A disk field descends through a regular coordinate on the quotient.
All covering conditions are geometric. In particular neither a bound on
the minimizers nor their convergence occurs in the definition. -/
noncomputable section
namespace TetrationEnergy.Single
open Set Filter Topology Metric
variable {L T κ B : ℝ} {X W H F : ℂ → ℂ}

def link (L : ℝ) (X : ℂ → ℂ) (x y : ℂ) : Prop :=
  x ∈ X '' disk ∧ y = Complex.exp (L*x)

def weight (y : ℂ) : ℝ := min ‖y‖ ‖y‖⁻¹

def logSpeed (W : ℂ → ℂ) (z : ℂ) : ℂ := deriv W z / W z

/-- Regular projection to the punctured plane. Fibre generation uses
only the elementary identifications on the two chart images. -/
structure OrbitCover (L T : ℝ) (X W : ℂ → ℂ) : Prop where
  diff : DifferentiableOn ℂ W (region L X)
  ne : ∀ z ∈ region L X, W z ≠ 0
  reg : ∀ z ∈ region L X, deriv W z ≠ 0
  periodic : ∀ z ∈ X '' disk, W (Complex.exp (L*z)) = W z
  fibers : ∀ x ∈ region L X, ∀ y ∈ region L X, W x = W y →
    Relation.EqvGen (link L X) x y
  bound : ∃ K : ℝ, 0 < K ∧ ∀ y : ℂ, y ≠ 0 →
    ∃ (V : ℂ → ℂ) (w : ℂ), (V = X ∨ V = image L X) ∧ w ∈ disk ∧ W (V w) = y ∧
      ‖logSpeed W (V w) * deriv V w‖^2 * ‖diskFactor T w‖ * weight y ≤ K * (1 - ‖w‖^2)

theorem region_open (hL : 0 < L) (hx : Regular X) : IsOpen (region L X) :=
  hx.open_image.union (hx.exp_image hL).open_image

theorem link.source {x y : ℂ} (h : link L X x y) : x ∈ region L X := Or.inl h.1

theorem link.target {x y : ℂ} (h : link L X x y) : y ∈ region L X := by
  obtain ⟨⟨w,hw,rfl⟩,rfl⟩ := h
  exact Or.inr ⟨w,hw,rfl⟩

theorem descends {A : ℂ → ℂ} {U : Set ℂ} (ho : IsOpen U)
    (hw : DifferentiableOn ℂ W U) (hr : ∀ z ∈ U, deriv W z ≠ 0)
    (hn : ∀ z ∈ U, W z ≠ 0) (hs : ∀ y : ℂ, y ≠ 0 → ∃ x ∈ U, W x = y)
    (ha : DifferentiableOn ℂ A U)
    (he : ∀ x ∈ U, ∀ y ∈ U, W x = W y → A x = A y) :
    ∃ f : ℂ → ℂ, f 0 = 0 ∧ DifferentiableOn ℂ f (univ \ {0}) ∧
      ∀ x ∈ U, f (W x) = A x := by
  classical
  have surj := hs
  choose p hp hp' using surj
  let f := fun y : ℂ => if h : y ≠ 0 then A (p y h) else 0
  have hf (x : ℂ) (hx : x ∈ U) : f (W x) = A x := by
    dsimp only [f]
    rw [dif_pos (hn x hx)]
    exact he _ (hp _ _) x hx (hp' _ _)
  refine ⟨f,by simp [f],?_,hf⟩
  intro y hy
  obtain ⟨x,hx,rfl⟩ := hs y hy.2
  have h := (hw.analyticOnNhd ho x hx).hasStrictDerivAt
  let g := h.localInverse W _ x (hr x hx)
  have hg : HasStrictDerivAt g (deriv W x)⁻¹ (W x) := h.to_localInverse (hr x hx)
  have h0 : g (W x) = x := (h.eventually_left_inverse (hr x hx)).self_of_nhds
  have hc : DifferentiableAt ℂ (A ∘ g) (W x) :=
    (ha.differentiableAt (ho.mem_nhds (h0.symm ▸ hx : g (W x) ∈ U))).comp _
      hg.hasDerivAt.differentiableAt
  apply DifferentiableAt.differentiableWithinAt
  refine hc.congr_of_eventuallyEq ?_
  filter_upwards [h.eventually_right_inverse (hr x hx),
    hg.hasDerivAt.continuousAt.eventually (ho.eventually_mem (show g (W x) ∈ U by rwa [h0]))] with y hy hy'
  exact (congrArg f hy.symm).trans (hf (g y) hy')

theorem OrbitCover.product (ho : OrbitCover L T X W) (hL : 0 < L) (hx : Regular X)
    (hf : field L X H) {x y : ℂ} (he : Relation.EqvGen (link L X) x y) :
    logSpeed W x * H x = logSpeed W y * H y := by
  induction he with
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ h1 h2 => exact h1.trans h2
  | rel x y hr =>
    have ht := hr.target
    rcases hr with ⟨hs,rfl⟩
    have h := (ho.diff.differentiableAt ((region_open hL hx).mem_nhds ht)).hasDerivAt
    have hh := h.comp x (((hasDerivAt_id' x).const_mul (L:ℂ)).cexp)
    have he : W ∘ (fun z : ℂ => Complex.exp (L*z)) =ᶠ[𝓝 x] W := by
      filter_upwards [hx.open_image.eventually_mem hs] with u hu
      exact ho.periodic u hu
    have hd : deriv W x = deriv W (Complex.exp (L*x)) * (Complex.exp (L*x)*(L*1)) :=
      he.deriv_eq.symm.trans hh.deriv
    rw [logSpeed,logSpeed,hd,ho.periodic x hs,hf.2 x hs]
    ring

theorem OrbitCover.quotient (ho : OrbitCover L T X W) (hL : 0 < L) (hx : Regular X)
    (hf : field L X H) :
    ∃ f : ℂ → ℂ, f 0 = 0 ∧ DifferentiableOn ℂ f (univ \ {0}) ∧
      ∀ x ∈ region L X, f (W x) = logSpeed W x * H x := by
  have hu := region_open hL hx
  refine descends (A := fun x => logSpeed W x * H x) hu ho.diff ho.reg ho.ne ?_ ?_ ?_
  · obtain ⟨K,_,hK⟩ := ho.bound
    intro y hy
    obtain ⟨V,w,hv,hw,he,_⟩ := hK y hy
    refine ⟨V w,?_,he⟩
    rcases hv with rfl|rfl
    · exact Or.inl (mem_image_of_mem _ hw)
    · exact Or.inr (mem_image_of_mem _ hw)
  · exact (((ho.diff.deriv hu).div ho.diff ho.ne).mul hf.1)
  · exact fun x hx' y hy he => ho.product hL hx hf (ho.fibers x hx' y hy he)

theorem OrbitCover.growth (ho : OrbitCover L T X W) (hf : DiskGrowth T B F)
    (ha : ∀ w ∈ disk, H (X w) = F w * deriv X w)
    (hb : ∀ w ∈ disk, H (image L X w) = F w * deriv (image L X) w)
    {f : ℂ → ℂ} (ff : ∀ x ∈ region L X, f (W x) = logSpeed W x * H x) :
    ∃ M : ℝ, 0 < M ∧ ∀ y : ℂ, y ≠ 0 → ‖f y‖^2 * weight y ≤ M^2 := by
  obtain ⟨K,hK,h⟩ := ho.bound
  refine ⟨K * B^2 + 1,by positivity,?_⟩
  intro y hy
  obtain ⟨V,w,hv,hw,he,hs⟩ := h y hy
  have hp : V w ∈ region L X ∧ H (V w) = F w * deriv V w := by
    rcases hv with rfl|rfl
    · exact ⟨Or.inl (mem_image_of_mem _ hw),ha w hw⟩
    · exact ⟨Or.inr (mem_image_of_mem _ hw),hb w hw⟩
  have hw' : 0 < 1 - ‖w‖^2 :=
    sub_pos.mpr (pow_lt_one₀ (norm_nonneg _) (mem_ball_zero_iff.mp hw) (by decide))
  have hn : 0 ≤ weight y := by unfold weight; positivity
  have h1 := mul_le_mul_of_nonneg_left (hf w hw)
    (show 0 ≤ ‖logSpeed W (V w) * deriv V w‖^2 * weight y by positivity)
  have h2 := mul_le_mul_of_nonneg_left hs (sq_nonneg B)
  have h3 : f y = (logSpeed W (V w)*deriv V w)*F w := by
    rw [← he,ff _ hp.1,hp.2]
    ring
  rw [h3,norm_mul,mul_pow]
  apply le_trans (b := K*B^2)
  · apply le_of_mul_le_mul_left _ hw'
    linarith
  · nlinarith [show 0 ≤ K*B^2 by positivity]

/-- A normalization stable under arbitrary nonzero choices of the period. -/
def FitsReal (W : ℂ → ℂ) (D : ℝ → ℝ) : Prop :=
  ∃ p : ℂ, p ≠ 0 ∧ ∀ x ∈ Icc (0:ℝ) 1, logSpeed W x = p * D x

def CoversUnit (L : ℝ) (X : ℂ → ℂ) : Prop :=
  ∀ x ∈ Icc (0:ℝ) 1, (x:ℂ) ∈ region L X

theorem OrbitCover.real_ne (ho : OrbitCover L T X W) (hu : CoversUnit L X)
    {D : ℝ → ℝ} (hd : FitsReal W D) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : D x ≠ 0 := by
  obtain ⟨p,_,hp⟩ := hd
  have he : logSpeed W x ≠ 0 := div_ne_zero (ho.reg _ (hu _ hx)) (ho.ne _ (hu _ hx))
  intro hz
  simp [hp x hx,hz] at he

theorem normalize_quotient {M : ℝ} (hm : 0 < M) {f : ℂ → ℂ} (h0 : f 0 = 0)
    (hd : DifferentiableOn ℂ f (univ \ {0}))
    (hb : ∀ y : ℂ, y ≠ 0 → ‖f y‖^2 * weight y ≤ M^2)
    {D h : ℝ → ℝ} {p : ℂ} (hp : p ≠ 0)
    (he : ∀ x ∈ Icc (0:ℝ) 1, W x ≠ 0 ∧ f (W x) = p * ↑(D x * h x)) : Lift D h := by
  have hm' : (M:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hm.ne'
  refine ⟨fun x => W x, fun z => f z / M, (M:ℂ)/p, by simp [h0],
    hd.div_const _,?_,?_,?_⟩
  · intro z hz hz'
    have hw : weight z = ‖z‖ := min_eq_left (hz'.trans ((one_le_inv₀ (norm_pos_iff.mpr hz)).mpr hz'))
    have hs := hb z hz
    rw [hw] at hs
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hm,div_pow,
      div_mul_eq_mul_div,div_le_iff₀ (by positivity),one_mul]
    exact hs
  · intro z hz
    have hs := hb z (norm_pos_iff.mp (zero_lt_one.trans_le hz))
    have hw : weight z = ‖z‖⁻¹ := min_eq_right ((inv_le_one_of_one_le₀ hz).trans hz)
    rw [hw, ← div_eq_mul_inv, div_le_iff₀ (by linarith)] at hs
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hm,div_pow,
      div_le_iff₀ (by positivity),mul_comm]
    exact hs
  · intro x hx
    refine ⟨(he x hx).1,?_⟩
    dsimp only
    rw [(he x hx).2]
    field_simp

theorem OrbitCover.lift (ho : OrbitCover L T X W) (hL : 0 < L) (hx : Regular X)
    (hu : CoversUnit L X) {D : ℝ → ℝ} (hd : FitsReal W D)
    (hf : field L X H) (hf' : DiskGrowth T B F)
    (ha : ∀ w ∈ disk, H (X w) = F w * deriv X w)
    (hb : ∀ w ∈ disk, H (image L X w) = F w * deriv (image L X) w)
    (hr : ∀ x ∈ Icc (0:ℝ) 1, ((H x).re:ℂ) = H x) :
    Lift D (fun x => (H x).re) := by
  obtain ⟨f,h0,hf,hq⟩ := ho.quotient hL hx hf
  obtain ⟨M,hm,hg⟩ := ho.growth hf' ha hb hq
  obtain ⟨p,hp,hp'⟩ := hd
  apply normalize_quotient (W := W) hm h0 hf hg hp
  intro x hx'
  refine ⟨ho.ne _ (hu x hx'),?_⟩
  rw [hq _ (hu x hx'),hp' x hx',Complex.ofReal_mul,hr x hx',mul_assoc]

theorem segment_limit (hκ : 1 < κ) (hu : CoversUnit L X)
    {φ : ℕ → ℕ} (d : ∀ i, Data (φ i)) (c : ℕ → ℝ)
    (ha : TendstoLocallyUniformlyOn (fun i z => (c i:ℂ)*(d i).A z)
      H atTop (X '' disk ∪ (image L X '' disk ∩ tube κ))) :
    (∀ x ∈ Icc (0:ℝ) 1, ((H x).re:ℂ) = H x) ∧
      TendstoUniformlyOn (fun i x => c i * (d i).left x) (fun x => (H x).re) atTop (Icc 0 1) := by
  have hmap : MapsTo Complex.ofReal (Icc (0:ℝ) 1)
      (X '' disk ∪ (image L X '' disk ∩ tube κ)) := by
    intro x hx
    rcases hu x hx with h|h
    · exact Or.inl h
    · exact Or.inr ⟨h,segment_in_tube hκ hx⟩
  have ht := (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact
    isCompact_Icc).mp (ha.comp Complex.ofReal hmap Complex.continuous_ofReal.continuousOn)
  have hr : TendstoUniformlyOn (fun i x => c i * (d i).left x)
      (fun x => (H x).re) atTop (Icc 0 1) := by
    simpa [Function.comp_def,real_A,Complex.mul_re] using
      Complex.uniformContinuous_re.comp_tendstoUniformlyOn ht
  refine ⟨?_,hr⟩
  intro x hx
  have ht' := ht.tendsto_at hx
  apply tendsto_nhds_unique _ ht'
  simpa [Function.comp_def,real_A] using
    (Complex.continuous_ofReal.continuousAt.tendsto.comp (hr.tendsto_at hx))

/-- Subsequence compactness and identification, from geometric data only. -/
theorem compact_of_cover (hL : 0 < L) (hk : 1 < κ) (ht : DiskTrace L T X)
    (hu : CoversUnit L X) (ho : X '' disk ∩ image L X '' disk ⊆ tube κ)
    (hw : OrbitCover L T X W) {D : ℝ → ℝ} (hd : FitsReal W D) :
    CompactLift L κ (traceGauge L T X) D := by
  intro φ hφ d hg c hp B hb
  have hx : Regular X := ⟨ht.1,ht.2.2.1⟩
  obtain ⟨ψ,F,hψ,_,ha,hb',hf⟩ :=
    montel_trace_subseq hL ht φ hφ d hg c hp B (hb.mono fun _ hi => hi.1)
  have hs : ∀ᶠ j in atTop, c (ψ j) * cost κ (d (ψ j)) ≤ B :=
    hψ.tendsto_atTop.eventually (hb.mono fun _ hi => hi.2)
  obtain ⟨H,he,ha',hb'',ht',_⟩ :=
    plane_field hk hL hx ho (hφ.comp hψ.tendsto_atTop) (d := fun j => d (ψ j))
      (c := fun j => c (ψ j)) (fun j => hp (ψ j)) hs ha hb'
  obtain ⟨hr,hc⟩ := segment_limit hk hu (fun j => d (ψ j)) (fun j => c (ψ j)) ht'
  exact ⟨ψ,_,hψ.tendsto_atTop,hw.lift hL hx hu hd he hf ha' hb'' hr,hc⟩

end TetrationEnergy.Single

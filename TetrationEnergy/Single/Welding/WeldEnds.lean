import TetrationEnergy.Single.Welding.WeldPlane

/-! Limits along the ends, uniform for a bounded vertical displacement. -/
noncomputable section
namespace TetrationEnergy.Single.Weld
open Set Metric Complex MeasureTheory Filter Topology Fixed
open scoped Real ComplexConjugate

variable {L h0 e : ℝ} {b : Box} {u : Cb}
variable {ι : Type} {l : Filter ι} [l.IsCountablyGenerated] {x y : ι → ℝ}

def total (L : ℝ) (u : Cb) : ℂ := ∫ t : ℝ, (J L t:ℂ)*exp (u t)
def leftH (L h0 e : ℝ) (u : Cb) := (h0:ℂ) + scale e (total L u / 2)
def limitVector (L h0 e : ℝ) (u : Cb) := exp (-leftH L h0 e u)

theorem total_mirror (L : ℝ) (u : Cb) : total L (mirror u) = conj (total L u) := by
  rw [total,total,← integral_conj,← integral_neg_eq_self (fun t : ℝ =>
    (J L t:ℂ)*exp (mirror u t))]
  simp [J_even,exp_conj]

theorem Solves.real_total (h : Certificate L) (he : |e| = 1) (hb : Bounds b h0)
    (hu : Solves b L h0 e u) : (total L u).im = 0 := by
  have hm : mirror u = u := BoundedContinuousFunction.ext fun x => by
    rw [mirror_apply,hu.symmetric h he hb,conj_conj]
  have hh := congrArg Complex.im (total_mirror L u)
  rw [hm,conj_im] at hh
  linarith

theorem Solves.norm_limit (h : Certificate L) (he : |e| = 1) (hb : Bounds b h0)
    (hu : Solves b L h0 e u) : ‖limitVector L h0 e u‖ = Real.exp (-h0) := by
  have hr := scale_re he (total L u / 2)
  rw [Complex.div_ofNat_im,hu.real_total h he hb,zero_div,abs_zero,zero_div,
    abs_eq_zero] at hr
  rw [limitVector,norm_exp,neg_re,leftH,add_re,ofReal_re,hr,add_zero]

theorem lin_left (h : Certificate L) (hu : mapsBox b u) :
    Tendsto (lin L u) atBot (𝓝 (total L u)) := by
  apply tendsto_integral_filter_of_dominated_convergence (F := linearTerm L u)
    (fun t => |J L t| * b.M) (Eventually.of_forall fun t => (linear_int h hu t).1)
    (Eventually.of_forall fun t => ae_of_all _ (linear_le hu L t)) (h.J_mass.1.abs.mul_const b.M)
  apply ae_of_all
  intro t
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_le_atBot t] with s hs
  simp [linearTerm,flip,sub_nonneg.mpr hs]

omit [l.IsCountablyGenerated] in
theorem decay_left (h : Certificate L) (hx : Tendsto x l atBot) :
    Tendsto (fun i => J L (x i)) l (𝓝 0) ∧ Tendsto (fun i => Jprime L (x i)) l (𝓝 0) := by
  have ht : Tendsto (fun i => 2*Real.exp (-|x i|)) l (𝓝 0) := by
    have ht := (Real.tendsto_exp_atBot.comp hx).const_mul (2:ℝ)
    rw [mul_zero] at ht
    apply ht.congr'
    filter_upwards [hx.eventually (eventually_le_atBot 0)] with i hi
    simp [abs_of_nonpos hi]
  constructor
  · exact squeeze_zero_norm (fun i => by
      rw [Real.norm_eq_abs]; exact (h.J_decay _).1.le) ht
  · exact squeeze_zero_norm (fun i => by
      rw [Real.norm_eq_abs]; exact (h.J_decay _).2.le) ht

theorem log_left (h : Certificate L) (hu : mapsBox b u) (hx : Tendsto x l atBot)
    (y : ι → ℝ) : Tendsto (fun i => logPart L u (x i) (y i)) l (𝓝 0) := by
  have hh := tendsto_integral_filter_of_dominated_convergence (l := l)
    (F := fun i => logTerm L u (x i) (y i)) (f := fun _ => (0:ℂ))
    (fun r => 0.091 * major b.a r) (Eventually.of_forall fun i => (log_int h hu _ _).1)
    (Eventually.of_forall fun i => log_le h hu _ _) ((major_int b.pos).const_mul (0.091:ℝ))
  rw [integral_zero] at hh
  apply hh
  filter_upwards [ae_diff 0] with r hr
  have ht := (decay_left h (tendsto_atBot_add_const_right l r hx)).2
  have hm := (ht.norm.mul_const (major b.a r))
  rw [norm_zero,zero_mul] at hm
  refine squeeze_zero_norm (fun i => ?_) hm
  rw [logTerm,norm_mul,Complex.norm_real]
  exact mul_le_mul_of_nonneg_left (norm_K_le b.pos hr (jump_re hu (x i) (y i) r))
    (norm_nonneg _)

omit [l.IsCountablyGenerated] in
theorem center_left (h : Certificate L) (hx : Tendsto x l atBot)
    (hy : ∀ᶠ i in l, e * y i ∈ Icc 0 (2*π)) :
    Tendsto (fun i => center L h0 e (x i) (y i)) l (𝓝 h0) := by
  have hh : Tendsto (fun i => (e * y i/(2*π)-1/2)*J L (x i)) l (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (decay_left h hx).1
    filter_upwards [hy] with i hi
    have hm := div_nonneg hi.1 (by positivity : 0 ≤ 2*π)
    have hs := (div_le_one (by positivity : 0 < 2*π)).mpr hi.2
    rw [Real.norm_eq_abs,abs_mul,abs_of_pos (h.J_pos _)]
    exact mul_le_of_le_one_left (h.J_pos _).le (abs_le.mpr ⟨by linarith,by linarith⟩)
  simpa only [center,add_zero] using hh.const_add h0

theorem H_left (h : Certificate L) (hu : mapsBox b u) (hx : Tendsto x l atBot)
    (hy : ∀ᶠ i in l, e * y i ∈ Icc 0 (2*π)) :
    Tendsto (fun i => H L h0 e u (x i) (y i)) l (𝓝 (leftH L h0 e u)) := by
  have hh := ((lin_left h hu).comp hx).div_const (2:ℂ) |>.sub (log_left h hu hx y)
  rw [sub_zero] at hh
  have hc : Continuous (scale e) := by unfold scale; fun_prop
  exact (continuous_ofReal.continuousAt.tendsto.comp (center_left (h0 := h0) h hx hy)).add
    ((hc.tendsto _).comp hh)

theorem vector_left (h : Certificate L) (hu : mapsBox b u) (hx : Tendsto x l atBot)
    (hy : ∀ᶠ i in l, e * y i ∈ Icc 0 (2*π)) :
    Tendsto (fun i => vector L h0 e u (atFiber u (x i) (y i))) l
      (𝓝 (limitVector L h0 e u)) := by
  simp only [vector,planeH_at hu]
  exact (H_left h hu hx hy).neg.cexp

theorem flip_y {r : ℝ} (he : |e| = 1) : e*(e*r) = r := by
  rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp he with rfl|rfl <;> ring

theorem Solves.H_reflect (h : Certificate L) (he : |e| = 1) (hb : Bounds b h0)
    (hu : Solves b L h0 e u) (x y : ℝ) :
    H L h0 e u (-x) y = conj (H L h0 e u x y) := by
  have hm : mirror u = u := BoundedContinuousFunction.ext fun r => by
    rw [mirror_apply,hu.symmetric h he hb,conj_conj]
  have hh := H_mirror hu.1 L h0 e (-x) y
  rwa [hm,neg_neg] at hh

theorem Solves.vector_right (h : Certificate L) (he : |e| = 1) (hb : Bounds b h0)
    (hu : Solves b L h0 e u) (hx : Tendsto x l atTop)
    (hy : ∀ᶠ i in l, e * y i ∈ Icc 0 (2*π)) :
    Tendsto (fun i => vector L h0 e u (atFiber u (x i) (y i))) l
      (𝓝 (conj (limitVector L h0 e u))) := by
  have ht := vector_left (h0 := h0) h hu.1 (tendsto_neg_atTop_atBot.comp hx) hy
  apply (Complex.continuous_conj.continuousAt.tendsto.comp ht).congr'
  filter_upwards with i
  change conj (vector L h0 e u (atFiber u (-x i) (y i))) = _
  rw [vector,vector,planeH_at hu.1,planeH_at hu.1,hu.H_reflect h he hb,← exp_conj,
    map_neg,conj_conj]

theorem limit_re_pos (h : Certificate L) (hu : mapsBox b u)
    (he : |e| = 1) (hb : Bounds b h0) (hw : b.width < π/2) :
    0 < (limitVector L h0 e u).re := by
  have ht : Tendsto (fun x : ℝ => H L h0 e u x 0) atBot (𝓝 (leftH L h0 e u)) :=
    H_left h hu tendsto_id (Eventually.of_forall fun _ => by simp [Real.pi_pos.le])
  have hi := le_of_tendsto (continuous_im.continuousAt.tendsto.comp ht).abs
    (Eventually.of_forall fun t => (H_im h hu he t 0).trans hb.sides)
  rw [limitVector,exp_re,neg_im,Real.cos_neg]
  exact mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo (abs_lt.mp (hi.trans_lt hw)))

theorem g_left (h : Certificate L) :
    Tendsto (fun x => g L x - x) atBot (𝓝 (ℓ L)) := by
  have hh : Tendsto (fun x : ℝ => 2*Real.exp x) atBot (𝓝 0) := by
    simpa using Real.tendsto_exp_atBot.const_mul (2:ℝ)
  have ht : Tendsto (fun x => ℓ L - (g L x - x)) atBot (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hh
    · intro x
      have hi := (h.seam_tail (-x)).1
      rw [g_odd] at hi
      linarith
    · intro x
      have hi := (h.seam_tail (-x)).2.1
      rw [g_odd,neg_neg] at hi
      linarith
  simpa using ht.const_sub (ℓ L)

end TetrationEnergy.Single.Weld

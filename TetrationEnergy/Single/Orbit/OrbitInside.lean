import TetrationEnergy.Single.Orbit.OrbitLift
import TetrationEnergy.Single.Welding.WeldStrips

/-! The actual second contraction provides the closed welding and all bounds
used below. Only the limiting slope of the real seam is needed. The
Lipschitz bound of the inverse transfers it to the whole half-open strip. -/

set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Orbit
open Set Complex Filter Topology Fixed Weld
open scoped Real

variable {L : ℝ} {u : Cb} {z : ℂ}

def velocity (L : ℝ) (u : Cb) (z : ℂ) :=
  exp (planeH L (innerHeight L) (-1) u (ψ L u z))

/-- A uniform derivative bound and a lower bound for the horizontal drift. -/
def Drift (L : ℝ) (f D : ℂ → ℂ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ z ∈ half L, ‖D z‖ ≤ C ∧ 4*|z.re| ≤ |(f z).re| + C

theorem inside_half (h : Certificate L) (p : Inside h u) :
    BijOn (ψ L u) (half L) (slice (baseGraph u)) := by
  have hv := p.vert
  have hf := p.edges
  have hmem {v : ℂ} (hv' : v ∈ Warp.closedBand (baseGraph u) (Warp.upper (baseGraph u))) :
      v ∈ slice (baseGraph u) ↔ innerSigma L u v ∈ half L := by
    have h₁ : (innerSigma L u v).im ∈ Icc 0 (θ L) := hv.maps_closed hf hv'
    have h₂ : Warp.vertical (innerSigma L u) v.re v.im = (innerSigma L u v).im := by
      simp [Warp.vertical]
    have ht := (hf v.re).2
    constructor
    · intro hm
      refine ⟨h₁.1,?_⟩
      rw [← h₂,← ht]
      exact hv.vertical_mono v.re hv' (right_mem_Icc.mpr (hv.ordered v.re).le) hm.2
    · intro hm
      refine ⟨hv'.1,lt_of_le_of_ne hv'.2 ?_⟩
      intro he
      change v.im = Warp.upper (baseGraph u) v.re at he
      rw [he,ht] at h₂
      exact hm.2.ne h₂.symm
  refine ⟨?_,?_,?_⟩
  · intro w hw
    obtain ⟨hm,he⟩ := hv.chi_closed_spec hf (half_core L hw)
    exact (hmem hm).mpr (by rwa [he])
  · intro v hv' w hw he
    exact (hv.chi_closed_spec hf (half_core L hv')).2.symm.trans
      ((congrArg (innerSigma L u) he).trans (hv.chi_closed_spec hf (half_core L hw)).2)
  · intro v hv'
    have hm : v ∈ Warp.closedBand (baseGraph u) (Warp.upper (baseGraph u)) :=
      ⟨hv'.1,hv'.2.le⟩
    exact ⟨innerSigma L u v,(hmem hm).mp hv',hv.chi_closed_left hf hm⟩

theorem inside_sewing (h : Certificate L) (p : Inside h u) :
    Sewing L (ψ L u) (velocity L u) := by
  have hc : ContinuousOn (ψ L u) (core L) := p.vert.chi_continuous p.edges
  refine ⟨hc,((planeH_cont h p.solved.1 _ _).comp_continuousOn hc).cexp,
    ?_,fun _ _ => exp_ne_zero _,?_,⟨_,inside_half h p⟩,fun z hz => p.reflect z (half_core L hz)⟩
  · intro w hw
    have hd : DifferentiableAt ℂ (ψ L u) w :=
      (p.vert.chi_analytic (p.edges.covers) w hw).differentiableAt
    exact hd.hasDerivAt.congr_deriv (p.inverse_deriv w hw)
  · intro t
    rw [advance_real h]
    simpa [Warp.point] using p.seam t

theorem inside_velocity_bound (h : Certificate L) (p : Inside h u) (hz : z ∈ core L) :
    ‖velocity L u z‖ ≤ Real.exp (innerHeight L + 0.24 + 0.17) := by
  have hm : ψ L u z ∈ Warp.closedBand (baseGraph u) (Warp.upper (baseGraph u)) :=
    (p.vert.chi_closed_spec p.edges hz).1
  have hdepth : (-1:ℝ) * depth u (ψ L u z) ∈ Icc 0 (2*π) := by
    simp only [Warp.closedBand,Warp.upper,baseGraph,mem_setOf_eq,mem_Icc] at hm
    unfold depth foot
    constructor <;> linarith
  rw [velocity,norm_exp,Real.exp_le_exp]
  exact (planeH_bounds h p.solved.1 (by norm_num : |(-1:ℝ)| = 1) (inner_bounds h) hdepth).1.2

theorem real_velocity_limit (h : Certificate L) (p : Inside h u) :
    Tendsto (fun t : ℝ => (exp (u t)).re) atBot (𝓝 (ν L)) := by
  have hl := vector_left (h0 := innerHeight L) h p.solved.1 (tendsto_id : Tendsto (fun t : ℝ => t) atBot atBot)
    (e := -1) (y := fun _ => 0) (Eventually.of_forall fun _ => by simp [Real.pi_pos.le])
  have hs := (inner_slopes h p.solved).1
  rw [hs] at hl
  have hn : innerSlope L ≠ 0 :=
    div_ne_zero h.lambda_ne (mul_ne_zero (mul_ne_zero two_ne_zero
      (ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero)
  have he : ((innerSlope L)⁻¹).re = ν L := by
    rw [innerSlope,inv_div,div_re,ν]
    simp [Λ]
  rw [← he]
  refine (continuous_re.continuousAt.tendsto.comp (hl.inv₀ hn)).congr' ?_
  filter_upwards with t
  change ((vector L (innerHeight L) (-1) u (atFiber u t ((fun _ : ℝ => (0:ℝ)) t)))⁻¹).re = _
  simp [atFiber,p.solved.vector_start,exp_neg]

theorem inside_real_drift (h : Certificate L) (p : Inside h u) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 4*|t| ≤ |(ψ L u t).re| + C := by
  obtain ⟨A,hA⟩ := eventually_atBot.mp ((real_velocity_limit h p).eventually (lt_mem_nhds h.nu))
  let C := 4*|A| + |(path u A).re|
  have hC : 0 ≤ C := by unfold C; positivity
  have hd (r : ℝ) : HasDerivAt (fun t : ℝ => (path u t).re) (exp (u r)).re r :=
    reCLM.hasFDerivAt.comp_hasDerivAt r (path_deriv u r)
  have hlow (t : ℝ) (ht : t ≤ 0) : 4*|t| ≤ |(path u t).re| + C := by
    rw [abs_of_nonpos ht]
    unfold C
    rcases le_or_gt A t with hle|hlt
    · linarith only [neg_le_abs A,hle,abs_nonneg (path u t).re,abs_nonneg (path u A).re]
    obtain ⟨r,hr,he⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ => (path u t).re)
      (fun r => (exp (u r)).re) hlt (fun s _ => (hd s).continuousAt.continuousWithinAt)
      (fun s _ => hd s)
    have hi : 4 < (exp (u r)).re := hA r hr.2.le
    rw [he,lt_div_iff₀ (sub_pos.mpr hlt)] at hi
    linarith only [hi,neg_le_abs A,le_abs_self (path u A).re,neg_le_abs (path u t).re]
  refine ⟨C,hC,fun t => ?_⟩
  have hp : ψ L u t = path u t := by simpa [Warp.point] using p.path_eq t
  rw [hp]
  rcases le_total t 0 with hn|hn
  · exact hlow t hn
  · have hh := hlow (-t) (neg_nonpos.mpr hn)
    rwa [p.solved.path_reflect h (by norm_num) (inner_bounds h),
      neg_re,conj_re,abs_neg,abs_neg] at hh

theorem inside_drift (h : Certificate L) (p : Inside h u) :
    Drift L (ψ L u) (velocity L u) := by
  obtain ⟨C,hC,hreal⟩ := inside_real_drift h p
  let M := Real.exp (innerHeight L + 0.24 + 0.17)
  have hM : 0 < M := Real.exp_pos _
  have ha := inv_pos.mpr p.vert.positive
  have ht := h.root.angle.1
  refine ⟨M + C + (innerRate L)⁻¹ * θ L,by positivity,fun z hz => ?_⟩
  have hv := inside_velocity_bound h p (half_core L hz)
  change ‖velocity L u z‖ ≤ M at hv
  have hh := lipschitzOnWith_iff_dist_le_mul.mp (p.vert.chi_lipschitz p.edges)
    _ (half_core L (real_half h z.re)) _ (half_core L hz)
  have hdist : dist (z.re:ℂ) z = z.im := by
    rw [dist_comm,dist_eq_norm,show z - (z.re:ℂ) = z.im*I by
      linear_combination -re_add_im z,norm_mul,norm_I,mul_one,norm_real,
      Real.norm_eq_abs,abs_of_nonneg hz.1]
  rw [hdist,dist_eq_norm] at hh
  have hd : |(ψ L u z.re).re - (ψ L u z).re| ≤ (innerRate L)⁻¹ * θ L :=
    (abs_re_le_norm (ψ L u z.re - ψ L u z)).trans
      (hh.trans (mul_le_mul_of_nonneg_left hz.2.le ha.le))
  have hb := norm_sub_norm_le (ψ L u z.re).re (ψ L u z).re
  simp only [Real.norm_eq_abs] at hb
  exact ⟨by linarith [mul_pos ha ht],by linarith only [hreal z.re,hd,hb,hM]⟩

end TetrationEnergy.Single.Orbit

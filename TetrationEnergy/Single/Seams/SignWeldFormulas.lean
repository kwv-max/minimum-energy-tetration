import TetrationEnergy.Single.Seams.SignWeldProfiles

/-!
# The identities A2–A5 in the original coordinates

The logarithmic ratio in A2 is an almost-everywhere formula. At a
possible diagonal singularity its assigned value does not affect the
integral. No exclusion of the boundary graph is needed.
-/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Weld
open Set Filter Topology Real Fixed Warp Contour MeasureTheory
open scoped ComplexConjugate
variable {L c T A x y t : ℝ} {u : Cb} {z : ℂ} {σ : ℂ → ℂ}

def separation (p q : ℝ) := sinh (p/2)^2 + sin (q/2)^2

def logRatio (u : Cb) (z : ℂ) (t : ℝ) :=
  log (separation (z.re + (path u t).re) (z.im - (path u t).im) /
       separation (z.re - (path u t).re) (z.im - (path u t).im))

private theorem separation_eq (p q : ℝ) :
    4*separation p q = 2*(cosh p - cos q) := by
  have hc := cosh_two_mul (p/2)
  have hs := cos_two_mul_eq_one_sub (q/2)
  rw [mul_div_cancel₀ _ two_ne_zero] at hc hs
  unfold separation
  linarith only [hc,hs,cosh_sq_sub_sinh_sq (p/2)]

private theorem logRatio_eq (hu : mapsBox outer u) (hz : 0 ≤ z.re) (ht : 0 < t)
    (hn : t ≠ foot u z) :
    logRatio u z t = 2 * pairedK u (foot u z) (depth u z) t := by
  have hx : (path u (foot u z)).re = z.re := (path_seam hu).parameter_spec _
  have hp := logDistance_pos_arg (add_pos_of_nonneg_of_pos hz (path_re_pos hu ht)).ne'
    (z.im-(path u t).im)
  have hm : z.re-(path u t).re ≠ 0 := by
    intro h
    exact hn ((path_seam hu).re_bijective.1.injective ((sub_eq_zero.mp h).symm.trans hx.symm))
  have hq := logDistance_pos_arg hm (z.im-(path u t).im)
  rw [logRatio,← mul_div_mul_left _ _ (by norm_num : (4:ℝ) ≠ 0),
    separation_eq,separation_eq,Real.log_div hp.ne' hq.ne',
    pairedK,distanceGap,depth,hx,logDistance,logDistance,
    show (path u t).im - (path u (foot u z)).im +
      ((path u (foot u z)).im - z.im) = -(z.im - (path u t).im) by ring,
    cos_neg,add_comm (path u t).re,← neg_sub z.re,cosh_neg]
  ring

/-- The real paired logarithm formula A2, in physical coordinates. -/
theorem Solves.planeH_integral (h : Certificate L) (hu : Solves outer L (h₀ L) 1 u)
    (hz : 0 ≤ z.re) :
    IntegrableOn (fun t => -Jprime L t * logRatio u z t) (Ioi (0:ℝ)) ∧
    (planeH L (h₀ L) 1 u z).im =
      (∫ t in Ioi (0:ℝ), -Jprime L t * logRatio u z t)/(4*π) := by
  have hx : 0 ≤ foot u z := by
    apply (path_seam hu.1).re_bijective.1.le_iff_le.mp
    simpa only [foot,path_re_zero,(path_seam hu.1).parameter_spec] using hz
  obtain ⟨hi,he⟩ := hu.H_pair h hx (depth u z)
  have hh : (fun t => -Jprime L t * logRatio u z t) =ᵐ[volume.restrict (Ioi 0)]
      (fun t => 2 * signDensity L u (foot u z) (depth u z) t) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi,ae_restrict_of_ae (ae_diff (foot u z))]
      with t ht hn
    rw [logRatio_eq hu.1 hz ht hn,signDensity]
    ring
  refine ⟨(integrable_congr hh).mpr (hi.const_mul 2),?_⟩
  rw [planeH,he,integral_congr_ae hh,integral_const_mul]
  ring

theorem Solves.tau_strict (h : Certificate L) (hu : Solves outer L (h₀ L) 1 u) (c : ℝ) :
    StrictMonoOn (tau u c) (Ici 0) := by
  have hs := path_seam hu.1
  have hp : StrictMono (parameter (path u)) := by
    intro r s hrs
    apply hs.re_bijective.1.lt_iff_lt.mp
    simpa only [hs.parameter_spec] using hrs
  have he : parameter (path u) 0 = 0 := by
    simpa only [path_re_zero] using hs.parameter_left 0
  intro r hr s hsr hrs
  have hm : 0 ≤ parameter (path u) r := he ▸ hp.monotone (show 0 ≤ r from hr)
  have hn := hm.trans (hp hrs).le
  simp only [tau,move,bottom,add_lt_add_iff_right,sub_lt_sub_iff_right]
  exact hu.path_im_increasing h hm hn (hp hrs)

theorem Solves.tau_deriv (h : Certificate L) (hu : Solves outer L (h₀ L) 1 u)
    (c : ℝ) (hx : 0 < x) :
    deriv (tau u c) x = tan (u (parameter (path u) x)).im ∧ 0 < deriv (tau u c) x := by
  let v := parameter (path u) x
  have hs := path_seam hu.1
  have hr : 0 < (Complex.exp (u v)).re := outer.pos.trans_le (hu.1.re_exp_ge v)
  have hd := HasDerivAt.of_local_left_inverse (hs.parameter_continuous.continuousAt (x := x))
    (path_re_deriv u v) hr.ne' (Eventually.of_forall hs.parameter_spec)
  have he : deriv (tau u c) x =
      (Complex.exp (u v)).im / (Complex.exp (u v)).re := by
    rw [div_eq_mul_inv]
    exact ((((path_im_deriv u v).comp x hd).sub_const (2*π)).add_const c).deriv
  rw [he]
  constructor
  · rw [Complex.exp_im,Complex.exp_re,mul_div_mul_left _ _ (exp_pos _).ne',tan_eq_sin_div_cos]
  · have hp : 0 < v := by
      apply hs.re_bijective.1.lt_iff_lt.mp
      simpa only [v,path_re_zero,hs.parameter_spec] using hx
    have hh := hu.expH_pos h (path_re_pos hu.1 hp)
    have hh' := planeH_at hu.1 L (h₀ L) 1 v 0
    rw [← step,hu.2,atFiber,Complex.ofReal_zero,zero_mul,sub_zero] at hh'
    rw [hh'] at hh
    exact div_pos hh hr

theorem Outside.deriv_sign (p : Outside L u c) (h : Certificate L)
    (hz : z ∈ flat (θ L) (2*π)) :
    Real.sign (deriv (χ L u c) z).im = Real.sign z.re := by
  have hm (t : ℝ) : point t z.im ∈ flat (θ L) (2*π) := point_flat.mpr hz
  have h₀ : (χ L u c (point 0 z.im)).re = 0 := by
    have he := p.reflect _ (flat_subset _ _ (hm 0))
    rw [show -conj (point 0 z.im) = point 0 z.im by simp [point]] at he
    have hh := congrArg Complex.re he
    rw [Complex.neg_re,Complex.conj_re] at hh
    linarith only [hh]
  have hs := (p.solved.inverse_row h (χ := χ L u c) (c := c) (y := z.im)
    (fun t => p.vert.chi_analytic p.edges.covers _ (hm t))
    (fun t => p.inverse_deriv _ (hm t)) h₀).1
  let w := χ L u c z - (c:ℂ)*Complex.I
  have hw : w.re = (χ L u c z).re := by simp [w]
  rw [p.inverse_deriv _ hz,translate]
  rcases lt_trichotomy z.re 0 with hr|hr|hr
  · have ht : w.re < 0 := by simpa only [hw,h₀,point_parts] using hs hr
    rw [Real.sign_of_neg hr,Real.sign_of_neg (p.solved.expH_neg h ht)]
  · have ht : w.re = 0 := by
      have he : point 0 z.im = z := by rw [← hr,point_parts]
      rw [hw,← he,h₀]
    rw [Complex.exp_im,p.solved.planeH_zero h ht,hr,sin_zero,mul_zero]
  · have ht : 0 < w.re := by simpa only [hw,h₀,point_parts] using hs hr
    rw [Real.sign_of_pos hr,Real.sign_of_pos (p.solved.expH_pos h ht)]

/-- The pointwise form of A4, including re-entry into the original band. -/
theorem Outside.profile_tangent (p : Outside L u c) (g : Maps.Extension L T σ)
    (hi : Maps.Compatible L T (χ L u c) σ)
    (hm : y ∈ Ioo (T-π) (T+2*π)) (ht : 0 < t)
    (hb : source σ t y ∈ band (tau u c) (upper (tau u c))) :
    deriv (fun r => profile σ r y) t =
      -tan (translate c (planeH L (h₀ L) 1 u) (source σ t y)).im ∧
    deriv (fun r => profile σ r y) t < 0 := by
  have hg := g.horizontal.row_mono_open hm
  have hs : 0 < abscissa σ t y := by
    apply hg.lt_iff_lt.mp
    rw [g.horizontal.abscissa_spec _ (Ioo_subset_Icc_self hm),horizontal,
      g.axis_re (Ioo_subset_Icc_self hm)]
    exact ht
  have hσ : σ =ᶠ[𝓝 (source σ t y)] Φ L u c := by
    have hv : source σ t y ∈ flat (T-π) (T+2*π) := point_flat.mpr hm
    filter_upwards [(band_open p.vert.bottom p.vert.top).mem_nhds hb,
      (flat_open _ _).mem_nhds hv] with w hw hw'
    have hm' := p.vert.maps_closed p.edges (band_subset _ _ hw)
    have hx : χ L u c (Φ L u c w) = w := p.vert.chi_closed_left p.edges (band_subset _ _ hw)
    have h := hi _ hm' (by rw [hx]; exact flat_subset _ _ hw')
    rwa [hx] at h
  have he := hσ.deriv_eq.trans (Band.base_deriv g.certificate p (band_subset _ _ hb)).deriv
  rw [(g.horizontal.profile_slope t hm).hasDerivAt.deriv]
  constructor
  · rw [he,translate,vector,Complex.exp_im,Complex.exp_re,Complex.neg_im,sin_neg,cos_neg,
      mul_div_mul_left _ _ (exp_pos _).ne',neg_div,tan_eq_sin_div_cos,translate]
  · apply div_neg_of_neg_of_pos _ (g.positive _ (point_closedFlat.mpr (Ioo_subset_Icc_self hm)))
    rw [he,translate]
    exact p.solved.vector_im_neg g.certificate (by simpa [source] using hs)

theorem middle_tangent (d : Band.Data L u c T A) (g : Maps.Extension L T σ)
    (hi : Maps.Compatible L T (χ L u c) σ) (hy : y ∈ Icc T (T+π)) (ht : t ∈ Ioc 0 6) :
    deriv (fun r => profile σ r y) t =
      -tan (translate c (planeH L (h₀ L) 1 u) (source σ t y)).im ∧
    deriv (fun r => profile σ r y) t < 0 := by
  have hm : y ∈ Ioo (T-π) (T+2*π) :=
    ⟨by linarith only [hy.1,pi_pos],by linarith only [hy.2,pi_pos]⟩
  exact d.p.profile_tangent g hi hm ht.1
    (d.middle_source g hi (by rw [abs_of_pos ht.1]; exact ht.2) hy)

theorem Outside.pole_integral (p : Outside L u c) (h : Certificate L) (ht : 0 < t) :
    (χ L u c (axis t)).im - π = (∫ r in (0:ℝ)..t, -(deriv (χ L u c) (axis r)).im) ∧
    0 < (χ L u c (axis t)).im - π := by
  have ha (r) : AnalyticAt ℂ (χ L u c) (axis r) :=
    p.vert.chi_analytic p.edges.covers _ (axis_flat h r)
  have hi : Continuous (fun r => -(deriv (χ L u c) (axis r)).im) :=
    continuous_iff_continuousAt.mpr fun r =>
      (Complex.continuous_im.continuousAt.comp
        ((ha r).deriv.continuousAt.comp (axis_deriv r).continuousAt)).neg
  constructor
  · rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => axis_im_deriv (ha r))
      (hi.intervalIntegrable _ _),show axis 0 = point 0 π by simp [axis,point],
      p.normalize,point_im]
  · exact sub_pos.mpr (by simpa [point,axis] using p.path_rise h ht)

end TetrationEnergy.Single.Weld

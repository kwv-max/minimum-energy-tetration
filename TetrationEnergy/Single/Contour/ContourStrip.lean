import TetrationEnergy.Single.Contour.ContourEnd

/-!
# Exterior path from strip coordinates

The curve lifted from t ∈ [0,5] lies in the exterior strip. Continuing
horizontally to the left can only decrease Re σ. The reciprocal chart
therefore gives exactly the two pieces needed by the contour estimate.
-/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Contour
open Set Real Fixed
open Complex (I)
variable {T d κ L t : ℝ} {χ σ U : ℂ → ℂ} {v : ℂ}

def inOuter (T : ℝ) (v : ℂ) : Prop := v.im ∈ Ioo T (π+T)
def outerU (T : ℝ) (v : ℂ) : ℂ := Complex.exp (v - ((π+T:ℝ):ℂ) * I)
def outerZ (T : ℝ) (v : ℂ) : ℂ := recip T (outerU T v)

/-- The exterior chart in the middle strip, with its inverse on the central line. -/
structure StripMaps (L T : ℝ) (χ σ U : ℂ → ℂ) : Prop where
  inverse : ∀ t ∈ Ioc (0:ℝ) 5, σ (χ (axis t)) = axis t
  increasing : ∀ v, inOuter T v → DifferentiableAt ℂ σ v ∧ 0 < (deriv σ v).re
  chart : ∀ v, inOuter T v → v ≠ (π:ℂ)*I → U (outerZ T v) = outerZ T v * J₀ L (σ v)

theorem outerU_eq (T : ℝ) (v : ℂ) :
    outerU T v = poleU T (-v.re) (v.im-π) := by
  rw [outerU,poleU]
  congr 1
  apply Complex.ext <;> simp
  ring

theorem outerU_add {r : ℝ} (hr : 0 < r) (T : ℝ) (v : ℂ) :
    outerU T (v + (log r : ℂ)) = r*outerU T v := by
  rw [outerU,outerU,add_comm v,add_sub_assoc,Complex.exp_add,
    ← Complex.ofReal_exp,exp_log hr]

theorem StripMaps.horizontal (h : StripMaps L T χ σ U) (hv : inOuter T v)
    {x : ℝ} (hx : x ≤ 0) : (σ (v + x)).re ≤ (σ v).re := by
  let f := fun z : ℂ => σ (v + z)
  have hm : Monotone (fun t : ℝ => (f t).re) := by
    have hd (t : ℝ) : inOuter T (v + t) := by simpa [inOuter] using hv
    have hd' (t : ℝ) : HasDerivAt f (deriv σ (v + t)) (t:ℂ) := by
      have hg := (h.increasing _ (hd t)).1.hasDerivAt
      simpa only [mul_one,Function.comp_def] using!
        hg.comp (t:ℂ) ((hasDerivAt_id' (t:ℂ)).const_add v)
    apply monotone_of_hasDerivAt_nonneg (fun t => (hd' t).real_of_complex)
    exact fun t => (h.increasing _ (hd t)).2.le
  simpa only [f,Complex.ofReal_zero,add_zero] using hm hx

theorem PoleLift.flat (h : PoleLift d χ)
    (ht : t ∈ Icc (0:ℝ) 5) : |(χ (axis t)).im - π| ≤ 0.625 := by
  linarith only [h.height ht,pow_le_pow_left₀ ht.1 ht.2 2]

theorem PoleLift.outer (h : PoleLift d χ) (p : PoleParameters T d (m L) (Y L))
    (ht : t ∈ Icc (0:ℝ) 5) : inOuter T (χ (axis t)) := by
  have hs := abs_le.mp (h.flat ht)
  exact ⟨by linarith only [hs.1,p.angle.2], by linarith only [hs.2,p.angle.1]⟩

theorem PoleLift.below (h : PoleLift d χ) (p : PoleParameters T d (m L) (Y L))
    (ht : t ∈ Icc (0:ℝ) 5) : (outerU T (χ (axis t))).im < 0 := by
  rw [outerU_eq]
  exact poleU_lower p _ (h.flat ht)

theorem PoleLift.small (h : PoleLift d χ) (p : PoleParameters T d (m L) (Y L))
    (ht : t ∈ Ioc (0:ℝ) 5) : ‖outerU T (χ (axis t))‖ < 1 := by
  rw [outerU_eq,poleU_norm,exp_lt_one_iff]
  exact neg_neg_of_pos (h.width p.lower ht).1

theorem StripMaps.pole (g : StripMaps L T χ σ U) (h : PoleLift d χ)
    (p : PoleParameters T d (m L) (Y L)) (hκ : κ = Y L*d/sin T)
    (ht : t ∈ Ioc (0:ℝ) 5) :
    farthest U (outerZ T (χ (axis t))) ^ 2 +
      0.02*Y L^2*‖outerZ T (χ (axis t))‖^2 ≤ κ^2 := by
  have hn : χ (axis t) ≠ π*I := by
    intro he
    have hn := (h.width p.lower ht).1
    rw [he] at hn
    simp at hn
  have he := g.chart _ (h.outer p (Ioc_subset_Icc_self ht)) hn
  rw [g.inverse _ ht,coordinate_pole L ht.1] at he
  rw [outerZ,outerU_eq] at he ⊢
  exact pole_margin p hκ ht (h.width p.lower ht) (h.height (Ioc_subset_Icc_self ht)) he

theorem StripMaps.edge (g : StripMaps L T χ σ U) (h : PoleLift d χ)
    (p : PoleParameters T d (m L) (Y L)) (hY : 1 ≤ Y L) (hκ : κ = Y L*d/sin T)
    {r : ℝ} (hr : r ∈ Ioo (0:ℝ) 1) :
    farthest U (recip T (r*outerU T (χ (axis 5)))) ≤ κ - 0.005*Y L := by
  have ht : (5:ℝ) ∈ Ioc 0 5 := by norm_num
  have ht' := Ioc_subset_Icc_self ht
  have hv := h.outer p ht'
  have hv' : inOuter T (χ (axis 5) + (log r:ℂ)) := by simpa [inOuter] using hv
  have hr' := (log_neg hr.1 hr.2).le
  have hs := g.horizontal hv hr'
  rw [g.inverse _ ht,axis,Complex.add_re,Complex.neg_re,Complex.ofReal_re,Complex.mul_I_re,
    Complex.ofReal_im,neg_zero,add_zero] at hs
  have hn : χ (axis 5) + (log r:ℂ) ≠ π*I := by
    intro he
    have hr₀ := congrArg Complex.re he
    rw [Complex.add_re,Complex.ofReal_re,Complex.mul_I_re,Complex.ofReal_im,neg_zero] at hr₀
    linarith only [hr₀,hr',(h.width p.lower ht).1]
  have hz : ‖outerZ T (χ (axis 5) + (log r:ℂ))‖ ≤ 1 := by
    rw [outerZ,outerU_add hr.1]
    apply (recip_lt_one p.angle' _).le
    simp only [Complex.mul_im,Complex.ofReal_im,Complex.ofReal_re,zero_mul,add_zero]
    exact mul_neg_of_pos_of_neg hr.1 (h.below p ht')
  have he := ray_margin p hY hκ hs hz (g.chart _ hv' hn)
  rwa [outerZ,outerU_add hr.1] at he

private theorem lift_start (h : PoleLift d χ) (T : ℝ) :
    outerU T (χ (axis 0)) = circleMap 0 1 (-T) := by
  rw [outerU_eq,h.center]
  simp [poleU_zero]

private theorem lifted_smooth (h : PoleLift d χ) (T : ℝ) {r : ℝ}
    (hr : r ∈ Icc (0:ℝ) 1) :
    ContDiffAt ℝ 1 (fun s => outerU T (χ (axis (5*s)))) r := by
  have ht : 5*r ∈ Icc (0:ℝ) 5 := ⟨by linarith only [hr.1],by linarith only [hr.2]⟩
  have hc : ContDiffAt ℝ 1 χ (axis (5*r)) := (h.analytic _ ht).contDiffAt.restrict_scalars ℝ
  have he : ContDiffAt ℝ 1 axis (5*r) := by
    exact Complex.ofRealCLM.contDiff.contDiffAt.neg.add contDiffAt_const
  have hs : ContDiffAt ℝ 1 (fun s : ℝ => 5*s) r := by fun_prop
  exact ((hc.comp r (he.comp r hs)).sub contDiffAt_const).cexp

private theorem lifted_simple (h : PoleLift d χ) (T : ℝ) (hd : 1 ≤ d) :
    deriv (fun s => outerU T (χ (axis (5*s)))) 0 ≠ 0 := by
  have ha := h.analytic 0 (by norm_num)
  have he : HasDerivAt (fun s : ℝ => 5*s) 5 0 := by
    simpa using (hasDerivAt_id' (0:ℝ)).const_mul 5
  have he' := (axis_comp (t := 5*0) (by simpa using ha)).scomp (0:ℝ) he
  have hs := (he'.sub_const (((π+T:ℝ):ℂ)*I)).cexp
  simp only [Function.comp_def,mul_zero,h.slope] at hs
  have hd' : (d:ℂ) ≠ 0 := by exact_mod_cast (zero_lt_one.trans_le hd).ne'
  unfold outerU
  rw [hs.deriv]
  exact mul_ne_zero (Complex.exp_ne_zero _) (smul_ne_zero (by norm_num) (neg_ne_zero.mpr hd'))

/-- Construct the lower half-plane path directly from the strip geometry. -/
def StripMaps.lowerPath (g : StripMaps L T χ σ U) (h : PoleLift d χ)
    (p : PoleParameters T d (m L) (Y L)) (hY : 1 ≤ Y L) (hκ : κ = Y L*d/sin T) :
    LowerPath κ T U where
  curve := fun r => outerU T (χ (axis (5*r)))
  origin := by rw [mul_zero,lift_start h]
  smooth := fun _ hr => lifted_smooth h T hr
  simple := lifted_simple h T p.lower
  lower := fun _ hr => h.below p ⟨by linarith only [hr.1],by linarith only [hr.2]⟩
  small := fun _ hr => h.small p ⟨by linarith only [hr.1],by linarith only [hr.2]⟩
  edge_gap := by
    refine ⟨0.005*Y L,mul_pos (by norm_num) p.Y_pos,?_⟩
    intro r hr
    rw [mul_one]
    exact g.edge h p hY hκ hr
  pole_gap := by
    refine ⟨0.02*Y L^2,mul_pos (by norm_num) (sq_pos_of_pos p.Y_pos),?_⟩
    intro r hr
    exact g.pole h p hκ (t := 5*r) ⟨by linarith only [hr.1],by linarith only [hr.2]⟩

open scoped ComplexConjugate in
theorem StripMaps.exteriorPath {b : ℝ} {X : ℂ → ℂ}
    (g : StripMaps L T χ σ U) (h : PoleLift d χ)
    (p : PoleParameters T d (m L) (Y L)) (hY : 1 ≤ Y L) (hκ : κ = Y L*d/sin T)
    (hx : DiskGeometry T b X) (hu : ExteriorMap L κ T b X U)
    (hr : ∀ w ∈ Metric.ball (0:ℂ) 1, X (conj w) = conj (X w)) :
    ExteriorPath κ T U := exteriorPath_of_half (p.scale_pos hκ) hx hu hr
      ((g.lowerPath h p hY hκ).half hx.angle)

end TetrationEnergy.Single.Contour

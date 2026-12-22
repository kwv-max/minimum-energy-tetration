import TetrationEnergy.Single.Contour.ContourTiltParams
import TetrationEnergy.Single.Contour.ContourAxis

/-!
# Exterior path from the signed Taylor bounds

Both bases allow t = 5 for the transition to the horizontal ray.
The transition is uniform in the order of the moment problem.
-/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Contour
open Set Real Fixed
open Complex (I)
open scoped ComplexConjugate
variable {T d κ L t D A a b μ : ℝ} {χ σ U : ℂ → ℂ}

namespace AxisBounds

variable (h : AxisBounds χ d a b) (p : SignedData T d (m L) (Y L) D A a b μ)

include h p in
theorem narrow (ht : t ∈ Icc (0:ℝ) 5) : |(χ (axis t)).im - π| ≤ 0.625 := by
  rcases ht.1.eq_or_lt with he|ht'
  · rw [← he,h.center]
    norm_num
  obtain ⟨hy,_,hl⟩ := h.height _ ⟨ht',ht.2⟩
  rw [abs_of_pos hy]
  exact hl.trans ((mul_le_mul_of_nonneg_left ht.2
    (mul_nonneg (by norm_num) p.pos_a)).trans p.narrow)

include h p in
theorem outer (ht : t ∈ Icc (0:ℝ) 5) : inOuter T (χ (axis t)) := by
  have hs := abs_le.mp (h.narrow p ht)
  exact ⟨by linarith only [hs.1,p.pole.angle.2], by linarith only [hs.2,p.pole.angle.1]⟩

include h p in
theorem below (ht : t ∈ Icc (0:ℝ) 5) :
    (outerU T (χ (axis t))).im < 0 := by
  rw [outerU_eq]
  exact poleU_lower p.pole _ (h.narrow p ht)

include h in
theorem inside (T : ℝ) (ht : t ∈ Ioc (0:ℝ) 5) :
    ‖outerU T (χ (axis t))‖ < 1 := by
  rw [outerU_eq,poleU_norm,exp_lt_one_iff]
  exact neg_neg_of_pos (h.width t ht).1

include h in
theorem smooth (T r : ℝ) : ContDiffAt ℝ 1 (fun s => outerU T (χ (axis (5*s)))) r := by
  have hc : ContDiffAt ℝ 1 χ (axis (5*r)) := (h.analytic _).contDiffAt.restrict_scalars ℝ
  have he : ContDiffAt ℝ 1 axis (5*r) :=
    Complex.ofRealCLM.contDiff.contDiffAt.neg.add contDiffAt_const
  have hs : ContDiffAt ℝ 1 (fun s : ℝ => 5*s) r := by fun_prop
  exact ((hc.comp r (he.comp r hs)).sub contDiffAt_const).cexp

include h in
theorem simple (T : ℝ) (hd : 1 ≤ d) :
    deriv (fun s => outerU T (χ (axis (5*s)))) 0 ≠ 0 := by
  have he : HasDerivAt (fun s : ℝ => 5*s) 5 0 := by
    simpa using (hasDerivAt_id' (0:ℝ)).const_mul 5
  have he' := (axis_comp (h.analytic (5*0))).scomp (0:ℝ) he
  have hs := (he'.sub_const (((π+T:ℝ):ℂ)*I)).cexp
  simp only [Function.comp_def,mul_zero,h.slope] at hs
  have hd' : (d:ℂ) ≠ 0 := by exact_mod_cast (zero_lt_one.trans_le hd).ne'
  unfold outerU
  rw [hs.deriv]
  exact mul_ne_zero (Complex.exp_ne_zero _) (smul_ne_zero (by norm_num) (neg_ne_zero.mpr hd'))

end AxisBounds

namespace StripMaps
variable (g : StripMaps L T χ σ U) (h : AxisBounds χ d a b)
    (p : SignedData T d (m L) (Y L) D A a b μ) (hκ : κ = Y L*d/sin T)
include g h p hκ

theorem signed_pole (ht : t ∈ Ioc (0:ℝ) 5) :
    farthest U (outerZ T (χ (axis t))) ^ 2 +
      μ*Y L^2*‖outerZ T (χ (axis t))‖^2 ≤ κ^2 := by
  have hn : χ (axis t) ≠ π*I := by
    intro he
    have hh := (h.width t ht).1
    rw [he] at hh
    simp at hh
  have he := g.chart _ (h.outer p (Ioc_subset_Icc_self ht)) hn
  rw [g.inverse _ ht,coordinate_pole L ht.1] at he
  rw [outerZ,outerU_eq] at he ⊢
  obtain ⟨hy,hq,hl⟩ := h.height t ht
  exact p.pole_margin hκ ht (h.width t ht) hy hq hl he

theorem signed_edge (hY : 1 ≤ Y L) {r : ℝ} (hr : r ∈ Ioo (0:ℝ) 1) :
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
    linarith only [hr₀,hr',(h.width _ ht).1]
  have hz : ‖outerZ T (χ (axis 5) + (log r:ℂ))‖ ≤ 1 := by
    rw [outerZ,outerU_add hr.1]
    apply (recip_lt_one p.pole.angle' _).le
    simp only [Complex.mul_im,Complex.ofReal_im,Complex.ofReal_re,zero_mul,add_zero]
    exact mul_neg_of_pos_of_neg hr.1 (h.below p ht')
  have he := ray_margin p.pole hY hκ hs hz (g.chart _ hv' hn)
  rwa [outerZ,outerU_add hr.1] at he

def signedPath (hY : 1 ≤ Y L) : LowerPath κ T U where
  curve := fun r => outerU T (χ (axis (5*r)))
  origin := by rw [mul_zero,outerU_eq,h.center]; simp [poleU_zero]
  smooth := fun r _ => h.smooth T r
  simple := h.simple T p.pole.lower
  lower := fun _ hr => h.below p ⟨by linarith only [hr.1],by linarith only [hr.2]⟩
  small := fun _ hr => h.inside T ⟨by linarith only [hr.1],by linarith only [hr.2]⟩
  edge_gap := by
    refine ⟨0.005*Y L,mul_pos (by norm_num) p.pole.Y_pos,?_⟩
    intro r hr
    rw [mul_one]
    exact g.signed_edge h p hκ hY hr
  pole_gap := by
    refine ⟨μ*Y L^2,mul_pos p.pos (sq_pos_of_pos p.pole.Y_pos),?_⟩
    intro r hr
    exact g.signed_pole h p hκ (t := 5*r) ⟨by linarith only [hr.1],by linarith only [hr.2]⟩

theorem signed_exterior {δ : ℝ} {X : ℂ → ℂ} (hY : 1 ≤ Y L)
    (hx : DiskGeometry T δ X) (hu : ExteriorMap L κ T δ X U)
    (hr : ∀ w ∈ Metric.ball (0:ℂ) 1, X (conj w) = conj (X w)) :
    ExteriorPath κ T U := exteriorPath_of_half (p.pole.scale_pos hκ) hx hu hr
      ((g.signedPath h p hκ hY).half hx.angle)

end StripMaps
end TetrationEnergy.Single.Contour

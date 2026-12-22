import TetrationEnergy.Single.Geometry.MapsCharts

/-!
# Actual images and overlap of the physical charts

The coordinate is injective on the open union in logarithmic space.
It follows that intersection, as well as union, passes through the
physical coordinate without adding any periodic copies.
-/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Maps
open Set Filter Topology Metric Real Warp
open Complex (I)
open scoped ComplexConjugate
variable {L T : ℝ} {σ : ℂ → ℂ} {v z : ℂ}

namespace Ordered
variable (g : Ordered L T σ)
include g

theorem X_bij : BijOn (X L T σ) disk (Fixed.J₀ L '' regionX σ T) := by
  apply (((g.J_inj.mono g.subX).bijOn_image).comp
    (g.horizontal.imageX.comp (liftX_bij g.angle))).congr
  intro w hw
  rw [X_eq _ _ (ball_subset_away _ hw)]
  exact J_down _ _

theorem pole_in_Z : (π:ℂ)*I ∈ closedRegionZ σ T := by
  rw [← g.pole]
  exact g.horizontal.closed_imageZ.mapsTo (pole_mem g.angle)

theorem J_regularZ (hv : v ∈ closedRegionZ σ T \ {π*I}) :
    1 + Complex.exp v ≠ 0 := by
  intro he
  apply hv.2
  apply exp_inj_Z g.order hv.1 g.pole_in_Z
  rw [Complex.exp_pi_mul_I]
  linear_combination he

theorem J_inj_Z : InjOn (Fixed.J₀ L) (closedRegionZ σ T \ {π*I}) :=
  fun _ hu _ hv he => exp_inj_Z g.order hu.1 hv.1
    ((J_eq_iff g.certificate (g.J_regularZ hu) (g.J_regularZ hv)).mp he)

theorem Z_bij : BijOn (Z L T σ) (away T \ {0}) (Fixed.J₀ L '' (closedRegionZ σ T \ {π*I})) := by
  have h := (g.horizontal.closed_imageZ.comp (liftZ_bij g.angle)).sdiff_singleton (zero_away T)
  rw [Function.comp_apply, liftZ_zero g.angle, g.pole] at h
  exact g.J_inj_Z.bijOn_image.comp h

theorem X_inj : InjOn (X L T σ) disk := g.X_bij.injOn

theorem Z_inj : InjOn (Z L T σ) (away T \ {0}) := g.Z_bij.injOn

theorem X_image : X L T σ '' disk = Fixed.J₀ L '' regionX σ T := g.X_bij.image_eq

theorem Z_image : Z L T σ '' (away T \ {0}) = Fixed.J₀ L '' (closedRegionZ σ T \ {π*I}) :=
  g.Z_bij.image_eq

end Ordered

namespace Welded
variable (g : Welded L T σ)
include g

theorem Y_bij : BijOn (image L (X L T σ)) disk (Fixed.J₀ L '' regionY σ T) := by
  apply (((g.J_inj.mono g.subY).bijOn_image).comp
    (g.horizontal.imageY.comp (liftY_bij g.angle))).congr
  exact fun _ hw => (g.Y_eq (ball_subset_away _ hw)).symm

theorem Y_inj : InjOn (image L (X L T σ)) disk := g.Y_bij.injOn

theorem Y_image : image L (X L T σ) '' disk = Fixed.J₀ L '' regionY σ T := g.Y_bij.image_eq

theorem region_eq : region L (X L T σ) = Fixed.J₀ L '' regionU σ T := by
  rw [region, g.X_image, g.Y_image, ← image_union, region_union g.order]

theorem overlap_eq :
    X L T σ '' disk ∩ image L (X L T σ) '' disk = Fixed.J₀ L '' overlap σ T := by
  rw [g.X_image, g.Y_image, ← g.J_inj.image_inter g.subX g.subY, region_overlap g.order]

theorem bottom (x : ℝ) :
    image L (X L T σ) (Strip.chi T (Strip.delta x 0)) ∈ X L T σ '' disk := by
  have h := delta_mem x (left_mem_Icc.mpr pi_pos.le)
  rw [g.Y_eq (Strip.chi_mem_away g.angle h), g.X_image]
  apply mem_image_of_mem
  apply g.Y_in_X
  rw [liftY, logParam_chi g.angle h]
  simp [Strip.delta]

theorem top (x : ℝ) :
    X L T σ (Strip.chi T (Strip.delta x π)) ∈ image L (X L T σ) '' disk := by
  have h := delta_mem x (right_mem_Icc.mpr pi_pos.le)
  rw [X_eq _ _ (Strip.chi_mem_away g.angle h), g.Y_image, ← J_down]
  apply mem_image_of_mem
  apply g.X_in_Y
  rw [liftX_chi g.angle h]
  simp [Strip.delta]
  ring

theorem region_complement :
    region L (X L T σ) =
      (insert (Fixed.P L) (insert (conj (Fixed.P L)) (Z L T σ '' (away T \ {0}))))ᶜ := by
  rw [g.region_eq, g.Z_image]
  ext z
  simp only [mem_compl_iff, mem_insert_iff, not_or]
  constructor
  · rintro ⟨u,hu,rfl⟩
    have h := J_ne_ends g.certificate (g.regularU hu)
    refine ⟨h.1,h.2,?_⟩
    rintro ⟨v,hv,he⟩
    have he' := (J_eq_iff g.certificate (g.J_regularZ hv) (g.regularU hu)).mp he
    have hm := mem_image_of_mem Complex.exp hu
    rw [exp_complement g.order] at hm
    exact hm.2 ⟨v,hv.1,he'⟩
  rintro ⟨hp,hq,hz⟩
  let t := (Fixed.P L - z)/(z - conj (Fixed.P L))
  have ht : t ≠ 0 := div_ne_zero (sub_ne_zero.mpr (Ne.symm hp)) (sub_ne_zero.mpr hq)
  have hm : t ∈ Complex.exp '' regionU σ T := by
    rw [exp_complement g.order]
    refine ⟨ht,?_⟩
    rintro ⟨u,hu,he⟩
    have h := J_inverse g.certificate hq he
    apply hz
    refine ⟨u,⟨hu,?_⟩,h.2⟩
    rintro rfl
    exact h.1 (by simp)
  obtain ⟨u,hu,he⟩ := hm
  exact ⟨u,hu,(J_inverse g.certificate hq he).2⟩

end Welded
end TetrationEnergy.Single.Maps

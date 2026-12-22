import TetrationEnergy.Single.Contour.ContourForm
import TetrationEnergy.Single.Montel.MontelExteriorMap

/-!
# The unnormalized angular form from the geometry of the two charts

The only additional path data beyond the disk and exterior maps are the
scalar radius, speed and distance margins of a finite chain. The constant
is independent of the order, the polynomial coefficients and the tail.
-/
noncomputable section
namespace TetrationEnergy.Single.Contour
open Real Set
variable {L κ T d : ℝ} {X U : ℂ → ℂ}

/-- A finite path in the reflected exterior, with the actual exterior
denominator computed from the chart U. -/
def ExteriorPath (κ T : ℝ) (U : ℂ → ℂ) : Prop :=
  Chain κ U (exteriorDen T U) (circleMap 0 1 (-T)) (circleMap 0 1 T)

theorem ExteriorPath.geometry (hp : ExteriorPath κ T U) (hκ : 0 < κ)
    (hx : DiskGeometry T d X) (hu : ExteriorMap L κ T d X U) :
    Geometry κ T U (exteriorDen T U) :=
  geometry_of_control hκ hx.angle (by linarith [hx.exponent] : -1 < 1/2-d)
    (by linarith [hu.exponent]) hu.continuous hu.den_continuous hu.diffU hu.diffV
    (fun _ hz => hu.den_ne hz) hu.reciprocal hp

/-- The complete signed quadratic form, bounded in absolute value. -/
theorem angularForm_bound (hL : 0 < L) (hκ : 0 < κ)
    (hx : DiskGeometry T d X) (hu : ExteriorMap L κ T d X U) (hp : ExteriorPath κ T U) :
    ∃ C : ℝ, 0 < C ∧ ∀ {n : ℕ} (u : Data n), u.Glued L →
      |Arc.angularForm T (pull u.A X) (pull u.B (image L X))| ≤
        C * traceGauge L T X n u * κ^(n+1) * ‖u.tail‖ := by
  have h := hp.geometry hκ hx hu
  obtain ⟨C,hC,hb⟩ := arcPair_bound h
  refine ⟨C * Real.sqrt 2,by positivity,?_⟩
  intro n u hg
  obtain ⟨A,ha,hc,he⟩ := exists_test hx hu.exponent.le hu.reciprocal hL hg
  rw [angularForm_eq h hx.angle hu.exponent.le hx.exponent hu.reciprocal
    (fun _ ht => hu.left hx ht) (fun _ ht => hu.right hx ht) u ha hc he, abs_neg]
  apply (Complex.abs_re_le_norm _).trans
  rw [mul_assoc C (Real.sqrt 2)]
  exact hb u ha

/-- The one-sided form used in the normalized strip argument. -/
theorem angularForm_cost (hL : 0 < L) (hκ : 0 < κ)
    (hx : DiskGeometry T d X) (hu : ExteriorMap L κ T d X U) (hp : ExteriorPath κ T U) :
    ∃ C : ℝ, 0 < C ∧ ∀ {n : ℕ} (u : Data n), u.Glued L →
      Arc.angularForm T (pull u.A X) (pull u.B (image L X)) ≤
        C * traceGauge L T X n u * cost κ u := by
  obtain ⟨C,hC,hb⟩ := angularForm_bound hL hκ hx hu hp
  refine ⟨C,hC,?_⟩
  intro n u hg
  refine (le_abs_self _).trans ((hb u hg).trans ?_)
  rw [mul_assoc _ (κ^(n+1)),cost]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one)
    (by unfold traceGauge; positivity)

/-- For the polynomial comparison data the form vanishes exactly. -/
theorem angularForm_polyData_zero (hL : 0 < L) (hκ : 0 < κ)
    (hx : DiskGeometry T d X) (hu : ExteriorMap L κ T d X U) (hp : ExteriorPath κ T U)
    (n : ℕ) :
    Arc.angularForm T (pull (polyData n L).A X) (pull (polyData n L).B (image L X)) = 0 := by
  obtain ⟨_,_,hb⟩ := angularForm_bound hL hκ hx hu hp
  have h := hb (polyData n L) ((glued_iff hL _).mpr (poly_fits n hL))
  rw [show (polyData n L).tail = 0 from rfl,norm_zero,mul_zero] at h
  exact abs_eq_zero.mp (le_antisymm h (abs_nonneg _))

end TetrationEnergy.Single.Contour

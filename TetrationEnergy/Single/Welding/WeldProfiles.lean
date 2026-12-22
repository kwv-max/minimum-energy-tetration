import TetrationEnergy.Single.Welding.WeldAxisBounds
import TetrationEnergy.Single.Welding.WeldAxisRise
import TetrationEnergy.Single.Axis.AxisInputs
import TetrationEnergy.Single.Axis.AxisSlope

/-! Profiles of the actual outer solutions for the two bases. -/
noncomputable section
namespace TetrationEnergy.Single.Weld
open Set Fixed
open scoped Real

variable {L A : ℝ} {u : Cb}

theorem axial_cont (h : Certificate L) (hu : Solves outer L (h₀ L) 1 u) :
    Continuous (axial L u) :=
  Complex.continuous_re.comp ((H_cont h hu.1 (h₀ L) 1).comp
    (continuous_const.prodMk continuous_id))

theorem axial_center (h : Certificate L) (hu : Solves outer L (h₀ L) 1 u) :
    h₀ L ≤ axial L u π := by
  simpa using axial_low h hu (y := π) ⟨Real.pi_pos.le,le_rfl⟩

theorem profile_two (hu : Solves outer (Real.log 2) (h₀ (Real.log 2)) 1 u) :
    Axis.Profile (Real.log 2) 0.060 0 (axial (Real.log 2) u) := by
  refine ⟨(axial_cont Fixed.two hu).continuousOn,(axial_mono Fixed.two hu).monotoneOn _,
    fun _ hy => axial_low Fixed.two hu hy,?_,
    fun _ hy => axial_high Fixed.two hu
      ((tight_two hu).slant.mono (by norm_num) hu.1) (by norm_num) hy⟩
  intro y hy
  simpa using (axial_center Fixed.two hu).trans (axial_mono Fixed.two hu hy.1)

theorem profile_e (hu : Solves outer 1 (h₀ 1) 1 u) :
    Axis.Profile 1 0.098 0.0139 (axial 1 u) := by
  refine ⟨(axial_cont Fixed.e hu).continuousOn,(axial_mono Fixed.e hu).monotoneOn _,
    fun _ hy => axial_low Fixed.e hu hy,?_,
    fun _ hy => axial_high Fixed.e hu
      ((tight_e hu).slant.mono (by norm_num) hu.1) le_rfl hy⟩
  intro y hy
  obtain ⟨h₁,h₂,h₃⟩ := Axis.slope_e
  have hq := axial_rise Fixed.e hu (by norm_num) (tight_e hu).steep
    (b := 0.6) (d := 1.6) (by norm_num) (by norm_num) h₁ h₂ hy.1
  linarith only [axial_center Fixed.e hu,
    (mul_le_mul_of_nonneg_right h₃ (sub_nonneg.mpr hy.1)).trans hq]

end TetrationEnergy.Single.Weld

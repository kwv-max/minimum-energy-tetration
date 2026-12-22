import TetrationEnergy.Single.Welding.WeldLocal
import TetrationEnergy.Single.Warp.WarpBoundary

/-! Coordinates on the graph strip for either orientation. -/
noncomputable section
namespace TetrationEnergy.Single.Weld
open Set Complex MeasureTheory Filter Topology Fixed
open scoped Real

variable {L e h0 x y : ℝ} {u : Cb} {b : Box} {z : ℂ}

def foot (u : Cb) (z : ℂ) := Warp.parameter (path u) z.re

def depth (u : Cb) (z : ℂ) := (path u (foot u z)).im - z.im

def domain (u : Cb) (e : ℝ) : Set ℂ := {z | e * depth u z ∈ Ioo 0 (2*π)}

theorem path_seam (hu : mapsBox b u) : Warp.Seam (path u) b.a :=
  ⟨b.pos,path_cont u,fun _ _ h => path_lower hu h⟩

theorem foot_cont (hu : mapsBox b u) : Continuous (foot u) :=
  (path_seam hu).parameter_continuous.comp continuous_re

theorem depth_cont (hu : mapsBox b u) : Continuous (depth u) :=
  (continuous_im.comp ((path_cont u).comp (foot_cont hu))).sub continuous_im

theorem domain_open (hu : mapsBox b u) (e : ℝ) : IsOpen (domain u e) :=
  isOpen_Ioo.preimage (continuous_const.mul (depth_cont hu))

theorem foot_atFiber (hu : mapsBox b u) (x y : ℝ) :
    foot u (atFiber u x y) = x := by
  simpa [foot,atFiber] using (path_seam hu).parameter_left x

theorem depth_atFiber (hu : mapsBox b u) (x y : ℝ) :
    depth u (atFiber u x y) = y := by
  rw [depth,foot_atFiber hu]
  simp [atFiber]

theorem recover (hu : mapsBox b u) (z : ℂ) : atFiber u (foot u z) (depth u z) = z := by
  apply Complex.ext
  · simpa [foot,atFiber] using (path_seam hu).parameter_spec z.re
  · simp [atFiber,depth]

theorem atFiber_domain (hu : mapsBox b u) (x : ℝ) (hy : e*y ∈ Ioo 0 (2*π)) :
    atFiber u x y ∈ domain u e := by
  change e * depth u (atFiber u x y) ∈ Ioo 0 (2*π)
  rwa [depth_atFiber hu]

end TetrationEnergy.Single.Weld

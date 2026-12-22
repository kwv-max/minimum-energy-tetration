import TetrationEnergy.Single.Contour.ContourCauchy
import TetrationEnergy.Single.Contour.ContourTiltParams

/-!
# The contour field of the geometric atlas

The horizontal inverse and its strip extension determine the whole path.
The two rows of BaseBounds are the intervals for T and d₀ from §3.
Neither the path nor any integral estimate is an input to this criterion.
-/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Contour
open Set Real Fixed
open scoped ComplexConjugate
variable {L T d d₀ κ : ℝ} {X U χ σ b : ℂ → ℂ}

/-- The two required scalar enclosures for each base. -/
def BaseBounds (L T d₀ : ℝ) : Prop :=
  (L = log 2 ∧ T ∈ Icc 1.294 1.319 ∧ 1.208 ≤ d₀) ∨
  (L = 1 ∧ T ∈ Icc 1.649 1.713 ∧ 1.280 ≤ d₀)

theorem BaseBounds.parameters (hc : BaseBounds L T d₀) :
    Certificate L ∧ PoleParameters T d₀ (m L) (Y L) := by
  rcases hc with ⟨rfl,hT,hd⟩ | ⟨rfl,hT,hd⟩
  · exact ⟨Fixed.two,(signed_two hT hd).pole⟩
  · exact ⟨Fixed.e,(signed_e hT hd).pole⟩

theorem BaseBounds.radius (hc : BaseBounds L T d₀) (hκ : κ = Y L*d₀/sin T) : 1 < κ := by
  obtain ⟨p,q⟩ := hc.parameters
  have hs := sin_pos_of_pos_of_lt_pi q.angle'.1 q.angle'.2
  rw [hκ,lt_div_iff₀ hs,one_mul]
  exact (sin_le_one _).trans_lt (p.Y_range.1.trans_le
    (le_mul_of_one_le_right q.Y_pos.le q.lower))

/-- Assemble the contour from the two strip maps, their approximation
and the geometry of the disk charts. The derivative at iπ is real by
reflection, and κ uses its real part. -/
theorem StripMaps.contour (g : StripMaps L T χ σ U)
    (hc : BaseBounds L T (deriv χ (axis 0)).re)
    (hκ : κ = Y L*(deriv χ (axis 0)).re/sin T)
    (ha : AnalyticOnNhd ℂ χ (Warp.flat (θ L) (2*π)))
    (hr : ∀ z ∈ Warp.closedFlat (θ L) (2*π), χ (-conj z) = -conj (χ z))
    (hz : χ (Warp.point 0 π) = Warp.point 0 π) (hf : PoleFit L χ b)
    (hx : DiskGeometry T d X) (hu : ExteriorMap L κ T d X U)
    (hs : ∀ w ∈ disk, X (conj w) = conj (X w)) : ExteriorPath κ T U := by
  obtain ⟨p,q⟩ := hc.parameters
  exact g.exteriorPath (hf.lift p ha hr hz) q p.Y_range.1.le hκ hx hu hs

end TetrationEnergy.Single.Contour

import TetrationEnergy.Single.Geometry.Atlas
import TetrationEnergy.WeldingRate

/-! Quantitative refinement for the single-order energy. The difference
between the two disk fields is unchanged by subtracting the same S. -/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Rate
open Set Filter Topology Real MeasureTheory
open scoped ComplexConjugate

variable {n : ℕ}

/-- The same holomorphic velocity in the two coordinate systems. -/
structure Profile (L T d : ℝ) (X H S : ℂ → ℂ) : Prop where
  physical : field L X H
  normalized : H 0 = 1
  analytic : AnalyticOnNhd ℂ S (away T)
  control : CornerControl T (1-d) S
  symmetry : ∀ z ∈ away T, S (conj z) = conj (S z)
  left : EqOn S (pull H X) disk
  right : EqOn S (pull H (image L X)) disk

def first (X S : ℂ → ℂ) (v : Data n) : ℂ → ℂ := pull v.A X - S

def second (L : ℝ) (X S : ℂ → ℂ) (v : Data n) : ℂ → ℂ := pull v.B (image L X) - S

def density (L T : ℝ) (X S : ℂ → ℂ) (v : Data n) : ℝ → ℝ :=
  Arc.weighted T (Arc.mass (first X S v) (second L X S v))

def gauge (L T : ℝ) (X S : ℂ → ℂ) : Gauge := fun _ v =>
  Real.sqrt ((2*π)⁻¹ * ∫ t in (0:ℝ)..2*π, density L T X S v t)

def decay (ν : ℝ) (n : ℕ) : ℝ := ((n:ℝ)+1)^(-ν)

def budget (κ ν : ℝ) (v : Data n) := κ^(n+1)*‖v.tail‖ + decay ν n

/-- The positive modes are tested against an arbitrary Hardy function. -/
def moment (T : ℝ) (S A : ℂ → ℂ) (n : ℕ) (t : ℝ) : ℂ :=
  let z := circleMap 0 1 t
  z^(n+1) * S (conj z) / Contour.root T z * A z

def SmallMoments (T d ν : ℝ) (S : ℂ → ℂ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (A : ℂ → ℂ) (K : ℝ), DifferentiableOn ℂ A disk →
    CornerControl T (1/2-d) A → Contour.Growth A K →
    ‖∫ t in (-T)..(2*π-T), moment T S A n t‖ ≤ C * K * decay ν n

/-- A collar inside the reflected disk, expressed in logarithmic coordinates. -/
def collar (a b : ℝ) : Set ℂ := {z | z.im ∈ Icc a b}

structure TailStrip (T ν a b y : ℝ) (S M E : ℂ → ℂ) : Prop where
  analytic : AnalyticOnNhd ℂ E (collar a b)
  trace : ∀ z : ℂ, z.im = y → E z = S (conj (Strip.chi T z)) - M (Strip.chi T z)
  bound : ∃ C : ℝ, 0 < C ∧ ∀ z ∈ collar a b, ‖E z‖ ≤ C * Real.exp (-ν * |z.re|)

def CollarData (T ν : ℝ) (S : ℂ → ℂ) : Prop :=
  ∃ (M E₀ E₁ : ℂ → ℂ) (ε : ℝ), ε ∈ Ioo 0 (π/2) ∧
    DifferentiableOn ℂ M disk ∧ CornerControl T 1 M ∧
    TailStrip T ν 0 ε 0 S M E₀ ∧ TailStrip T ν (π-ε) π π S M E₁

end TetrationEnergy.Single.Rate

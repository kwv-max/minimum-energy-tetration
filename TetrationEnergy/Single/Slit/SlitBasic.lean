import TetrationEnergy.Single.KneserUniqueness
import TetrationEnergy.Single.Kneser.KneserEnds

/-! The complex height is the inverse of one translate of the fundamental
Abel domain. We evaluate the required signed iterate on its representative. -/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Slit
open Set Filter Topology Complex Fixed Orbit
open scoped Real ComplexConjugate

variable {L : ℝ} {A : ℂ → ℂ} {z x : ℂ} {n : ℤ}


def domain : Set ℂ := {z | -2 < z.re ∨ z.im ≠ 0}

def forward (L : ℝ) (x : ℂ) := exp ((L : ℂ)*x)
def backward (L : ℝ) (x : ℂ) := log x / (L : ℂ)

def iterate (L : ℝ) : ℤ → ℂ → ℂ
  | .ofNat k => (forward L)^[k]
  | .negSucc k => (backward L)^[k+1]

def Represents (L : ℝ) (A : ℂ → ℂ) (z x : ℂ) (n : ℤ) : Prop :=
  x ∈ lensHalf L ∧ z = A x + n

def pair (L : ℝ) (A : ℂ → ℂ) (z : ℂ) : ℂ × ℤ :=
  Classical.epsilon (fun p => Represents L A z p.1 p.2)

def basePoint (L : ℝ) (A : ℂ → ℂ) (z : ℂ) := (pair L A z).1
def level (L : ℝ) (A : ℂ → ℂ) (z : ℂ) := (pair L A z).2

def tower (L : ℝ) (A : ℂ → ℂ) (z : ℂ) := iterate L (level L A z) (basePoint L A z)

theorem real_mem {t : ℝ} : (t:ℂ) ∈ domain ↔ -2 < t := by simp [domain]

theorem up_mem (hz : z ∈ domain) : z+1 ∈ domain := by
  simp only [domain,mem_setOf_eq,add_re,one_re,add_im,one_im,add_zero] at *
  exact hz.imp_left fun h => by linarith

theorem domain_open : IsOpen domain :=
  (isOpen_lt continuous_const continuous_re).union (isOpen_ne_fun continuous_im continuous_const)

theorem half_condition (h : Certificate L) :
    x ∈ lensHalf L ↔ m L ≤ x.re ∧ ‖x‖ < ‖P L‖ := by
  rw [lensHalf_eq h]; rfl

theorem half_fundamental (h : Certificate L) (hx : x ∈ lensHalf L) : x ∈ fundamental L := by
  rw [← lens_eq_fundamental h]
  exact lensHalf_subset L hx

theorem zero_iterate (x : ℂ) : iterate L 0 x = x := rfl

theorem int_nonneg (k : ℕ) : iterate L (k : ℤ) = (forward L)^[k] := rfl

theorem int_neg (k : ℕ) : iterate L (-(k : ℤ)) = (backward L)^[k] := by
  cases k <;> rfl

end TetrationEnergy.Single.Slit

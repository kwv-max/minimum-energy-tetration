import TetrationEnergy.Single.Rate.Basic

/-! Weights for compactness and the normalized sequence that would witness
failure of the improved bound. The order of each datum is recorded explicitly. -/

set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Rate
open Set Filter Topology Metric

def depth (w : ℂ) : ℝ := 1 - ‖w‖^2

def window (T p : ℝ) (w : ℂ) : ℝ :=
  (depth w)^p * Real.sqrt (depth w / ‖diskFactor T w‖)

def Controlled (T p B : ℝ) (F : ℂ → ℂ) : Prop :=
  ∀ w ∈ disk, window T p w * ‖F w‖ ≤ B

def scaledFirst {n : ℕ} (X S : ℂ → ℂ) (v : Data n) (c : ℝ) (w : ℂ) : ℂ :=
  (c : ℂ) * first X S v w

def scaledSecond {n : ℕ} (L : ℝ) (X S : ℂ → ℂ) (v : Data n) (c : ℝ) (w : ℂ) : ℂ :=
  (c : ℂ) * second L X S v w

/-- A sequence with bounded weighted fields and a nonvanishing weighted
value in the upper half of the disk, normalized at the improved scale. -/
structure Escape (L κ T ν : ℝ) (X S : ℂ → ℂ) where
  order : ℕ → ℕ
  data : ∀ i, Data (order i)
  c : ℕ → ℝ
  w : ℕ → ℂ
  limit : ℂ
  exponent : 4 < ν
  grows : Tendsto order atTop atTop
  glued : ∀ i, (data i).Glued L
  bounds : ∃ C : ℝ, 0 < C ∧ ∀ i,
    gauge L T X S (order i) (data i) ≤ C * decay ν (order i) ∧
    κ^(order i+1) * ‖(data i).tail‖ ≤ C * decay ν (order i)
  positive : ∀ i, 0 < c i
  mem : ∀ i, w i ∈ disk
  upper : ∀ i, 0 ≤ (w i).im
  converges : Tendsto w atTop (𝓝 limit)
  closed : limit ∈ closedBall (0 : ℂ) 1
  first_bound : ∀ i, Controlled T (ν-2) 2 (scaledFirst X S (data i) (c i))
  second_bound : ∀ i, Controlled T (ν-2) 2 (scaledSecond L X S (data i) (c i))
  large : ∀ i, 1/2 ≤ window T (ν-2) (w i) * ‖scaledFirst X S (data i) (c i) (w i)‖
  small : Tendsto (fun i => c i * decay (2*(ν-1)) (order i)) atTop (𝓝 0)
  gap : TendstoUniformlyOn (fun i z => window T (ν-2) z *
    ‖scaledFirst X S (data i) (c i) z - scaledSecond L X S (data i) (c i) z‖) 0 atTop disk

namespace Escape
variable {L κ T ν : ℝ} {X S : ℂ → ℂ}

abbrev F (e : Escape L κ T ν X S) (i : ℕ) := scaledFirst X S (e.data i) (e.c i)
abbrev G (e : Escape L κ T ν X S) (i : ℕ) := scaledSecond L X S (e.data i) (e.c i)

end Escape
end TetrationEnergy.Single.Rate

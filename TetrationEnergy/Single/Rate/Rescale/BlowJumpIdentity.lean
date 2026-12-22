import TetrationEnergy.Single.Rate.Rescale.BlowChart

/-!
# Exact jump identities in the straightened coordinate

The multiplier transports a physical field unchanged through the shift.
The same reference profile is removed from both sides at the aligned
physical point before the remainder is estimated.
-/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Rate.EndParam
open Set Filter Topology Real
open Complex (I)
variable {L T d : ℝ} {D σ z : ℂ} {X Y H S : ℂ → ℂ} {n : ℕ}

theorem weighted_pull (p : EndParam T D X Y) (hσ : σ*D = 2*(π:ℂ)*I)
    (hz : p.Aligned z) (A : ℂ → ℂ) :
    p.weighted σ (pull A X) (z+D) = p.weighted σ (pull A Y) z := by
  obtain ⟨_,_,_,_,he,hd⟩ := hz
  rw [weighted,weighted,multiplier,multiplier,pull,pull,multiplier_period hσ,he,
    div_mul_div_comm,div_mul_div_comm,mul_comm (deriv p.chart (z+D)),
    mul_comm (deriv p.chart z),hd]

variable (p : EndParam T D X (image L X)) (hs : Profile L T d X H S)
    (hσ : σ*D = 2*(π:ℂ)*I) (hz : p.Aligned z)
include hs hσ hz

theorem weighted_jump (v : Data n) :
    p.weighted σ (first X S v) (z+D) - p.weighted σ (first X S v) z =
      p.multiplier σ z * (second L X S v (p.chart z) - first X S v (p.chart z) -
        (v.B (image L X (p.chart z)) - v.A (image L X (p.chart z))) /
          deriv (image L X) (p.chart z)) := by
  have h := p.weighted_pull hσ hz (fun x => v.A x - H x)
  rw [weighted,weighted,first,second,Pi.sub_apply,Pi.sub_apply,Pi.sub_apply,
    hs.left hz.2.1,hs.right hz.1]
  simp only [weighted,pull,sub_div] at h ⊢
  linear_combination h

theorem scaled_jump (v : Data n) (c : ℝ) :
    p.weighted σ (scaledFirst X S v c) (z+D) - p.weighted σ (scaledSecond L X S v c) z =
      -p.multiplier σ z * ((c:ℂ) *
        (v.B (image L X (p.chart z)) - v.A (image L X (p.chart z))) /
          deriv (image L X) (p.chart z)) := by
  have h := p.weighted_jump hs hσ hz v
  simp only [weighted,scaledFirst,scaledSecond] at h ⊢
  linear_combination (c:ℂ) * h

theorem scaled_jump_shift (v : Data n) (c : ℝ) :
    p.weighted σ (scaledFirst X S v c) (z+D) - p.weighted σ (scaledSecond L X S v c) z =
      -p.multiplier σ (z+D) * ((c:ℂ) *
        (v.B (X (p.chart (z+D))) - v.A (X (p.chart (z+D)))) /
          deriv X (p.chart (z+D))) := by
  rw [p.scaled_jump hs hσ hz v c,neg_mul,neg_mul]
  exact congrArg Neg.neg (p.weighted_pull hσ hz (fun x => (c:ℂ)*(v.B x - v.A x))).symm

theorem scaled_first_jump (v : Data n) (c : ℝ) :
    p.weighted σ (scaledFirst X S v c) (z+D) - p.weighted σ (scaledFirst X S v c) z =
      p.multiplier σ z * (scaledSecond L X S v c (p.chart z) -
        scaledFirst X S v c (p.chart z) - (c:ℂ) *
          (v.B (image L X (p.chart z)) - v.A (image L X (p.chart z))) /
            deriv (image L X) (p.chart z)) := by
  rw [← sub_add_sub_cancel _ (p.weighted σ (scaledSecond L X S v c) z),
    p.scaled_jump hs hσ hz v c,weighted,weighted]
  ring

end TetrationEnergy.Single.Rate.EndParam

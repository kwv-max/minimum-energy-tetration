import TetrationEnergy.Single.Band.BandSeam

/-! Global formula. The ceiling counts upward translations to the
representative in the basic band. Above it we need a single upper step. -/

set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Band
open Complex Set Filter Topology Weld Fixed
open Fixed.Gluing (period down up)
open scoped Real ComplexConjugate

def shifted (n : ℕ) (z : ℂ) := z + (n : ℂ)*period

def index (u : Cb) (c : ℝ) (z : ℂ) : ℕ := ⌈-gap u c z/(2*π)⌉₊

def extended (L : ℝ) (u : Cb) (c : ℝ) (z : ℂ) : ℂ :=
  if 2*π < gap u c z then up L (Φ L u c (z-period))
  else (down L)^[index u c z] (Φ L u c (shifted (index u c z) z))

variable {u : Cb} {L c : ℝ} {n : ℕ} {z : ℂ}

@[simp] theorem shifted_zero (z : ℂ) : shifted 0 z = z := by simp [shifted]
@[simp] theorem shifted_one (z : ℂ) : shifted 1 z = z+period := by simp [shifted]

theorem shifted_succ (n : ℕ) (z : ℂ) : shifted (n+1) z = shifted n z + period := by
  simp [shifted,add_mul,add_assoc]

theorem shifted_deriv (n : ℕ) (z : ℂ) : HasDerivAt (shifted n) 1 z :=
  (hasDerivAt_id' z).add_const _

@[simp] theorem shifted_re (n : ℕ) (z : ℂ) : (shifted n z).re = z.re := by
  simp [shifted,mul_re,Gluing.period_re]

theorem shifted_im (n : ℕ) (z : ℂ) : (shifted n z).im = z.im + n*(2*π) := by
  simp [shifted,mul_im,period_im]

theorem gap_shifted (u : Cb) (c : ℝ) (n : ℕ) (z : ℂ) :
    gap u c (shifted n z) = gap u c z + n*(2*π) := by
  rw [gap,gap,shifted_re,shifted_im]
  ring

theorem index_zero (hz : 0 ≤ gap u c z) : index u c z = 0 :=
  Nat.ceil_eq_zero.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hz) Real.two_pi_pos.le)

theorem index_of_mem (hz : gap u c (shifted n z) ∈ Ico 0 (2*π)) : index u c z = n := by
  cases n with
  | zero => rw [shifted_zero] at hz; exact index_zero hz.1
  | succ n =>
    rw [gap_shifted,Nat.cast_succ] at hz
    rw [index,Nat.ceil_eq_iff (Nat.succ_ne_zero _),Nat.succ_sub_one,Nat.cast_succ,
      lt_div_iff₀ Real.two_pi_pos,div_le_iff₀ Real.two_pi_pos]
    constructor <;> linarith only [hz.1,hz.2]

theorem index_mem (hz : gap u c z < 2*π) :
    gap u c (shifted (index u c z) z) ∈ Ico 0 (2*π) := by
  rw [gap_shifted]
  by_cases hn : index u c z = 0
  · have he := (div_le_iff₀ Real.two_pi_pos).mp (Nat.ceil_eq_zero.mp hn)
    rw [hn,Nat.cast_zero,zero_mul,add_zero]
    exact ⟨by linarith only [he],hz⟩
  · have he := (Nat.ceil_eq_iff hn).mp (show ⌈-gap u c z/(2*π)⌉₊ = index u c z by rfl)
    rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hn),Nat.cast_one,
      lt_div_iff₀ Real.two_pi_pos,div_le_iff₀ Real.two_pi_pos] at he
    exact ⟨by linarith only [he.2],by linarith only [he.1]⟩

theorem extended_lower (L : ℝ) (hz : gap u c (shifted n z) ∈ Ico 0 (2*π)) :
    extended L u c z = (down L)^[n] (Φ L u c (shifted n z)) := by
  have hh := index_of_mem hz
  rw [gap_shifted] at hz
  have ht : gap u c z ≤ 2*π := by
    linarith only [hz.2,mul_nonneg (Nat.cast_nonneg n) Real.two_pi_pos.le]
  rw [extended,if_neg (not_lt.mpr ht),hh]

theorem extended_base (L : ℝ) (hz : z ∈ base u c) : extended L u c z = Φ L u c z := by
  obtain ⟨hl,hu⟩ := mem_base.mp hz
  rw [extended,if_neg (not_lt.mpr hu),index_zero hl,shifted_zero,Function.iterate_zero_apply]

theorem extended_upper (L : ℝ) (hz : 2*π < gap u c z) :
    extended L u c z = up L (Φ L u c (z-period)) := if_pos hz

theorem lower_local (L : ℝ) (hz : gap u c (shifted n z) ∈ Ioo (-(2*π)) (2*π)) :
    extended L u c z = (down L)^[n] (lowerPatch L u c (shifted n z)) := by
  rw [lowerPatch]
  split
  · rename_i he
    have hh : gap u c (shifted (n+1) z) ∈ Ico 0 (2*π) := by
      rw [shifted_succ,gap_add]
      exact ⟨by linarith only [hz.1],by linarith only [he]⟩
    rw [extended_lower L hh,shifted_succ,Function.iterate_succ_apply]
  · rename_i he
    exact extended_lower L (n := n) ⟨le_of_not_gt he,hz.2⟩

theorem upper_local (L : ℝ) (hz : 0 ≤ gap u c z) :
    extended L u c z = upperPatch L u c z := by
  rw [extended,upperPatch,index_zero hz,shifted_zero,Function.iterate_zero_apply]

end TetrationEnergy.Single.Band

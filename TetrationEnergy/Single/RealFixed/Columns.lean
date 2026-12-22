import TetrationEnergy.Single.RealFixed.Poisson

/-! The positive columns of the normalized seam have negative drift. -/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.RealFixed
open Real Finset

variable {L : ℝ} (b : Param L)

def col (t : ℝ) (j i : ℕ) :=
  weight t i * mass (t*(j:ℝ)) i / (t * weight t (j+1))

def bonus (t : ℝ) (j : ℕ) :=
  (1-t)*(j:ℝ) / (t * weight t (j+1))

def first (t : ℝ) (j : ℕ) := t*j + bonus t j

def cube (t : ℝ) (j : ℕ) :=
  let x := t*(j:ℝ)
  x^3+3*x^2+x+bonus t j*(3*x^2+6*x+1)

theorem Param.denom (j : ℕ) : b.t * weight b.t (j+1) = 1+(1-b.t)*j := by
  unfold weight slope
  have h := b.pos
  push_cast
  field_simp
  ring

theorem Param.col_nonneg (j i : ℕ) : 0 ≤ col b.t j i :=
  div_nonneg (mul_nonneg (b.weight_pos _).le (mass_nonneg
    (mul_nonneg b.pos.le (Nat.cast_nonneg _)) _)) (mul_pos b.pos (b.weight_pos _)).le

theorem Param.col_sum (j : ℕ) : HasSum (col b.t j) 1 := by
  have ht := b.pos
  have h := ((mass_sum (b.t*j)).add
    ((moment1 (b.t*j)).mul_left (slope b.t))).div_const (b.t * weight b.t (j+1))
  have he : 1 + slope b.t * (b.t*j) = b.t * weight b.t (j+1) := by
    rw [b.denom]
    unfold slope
    field_simp
  rw [he,div_self (mul_pos b.pos (b.weight_pos _)).ne'] at h
  refine h.congr_fun fun i => ?_
  unfold col weight
  ring

theorem Param.first_sum (j : ℕ) :
    HasSum (fun i : ℕ => (i:ℝ) * col b.t j i) (first b.t j) := by
  have ht := b.pos
  have h := ((moment1 (b.t*j)).add
    ((moment2 (b.t*j)).mul_left (slope b.t))).div_const (b.t * weight b.t (j+1))
  have he : (b.t*j + slope b.t * ((b.t*j)^2+b.t*j)) / (b.t * weight b.t (j+1)) =
      first b.t j := by
    unfold first bonus
    have hd := mul_pos b.pos (b.weight_pos (j+1))
    rw [div_eq_iff hd.ne', add_mul]
    conv_rhs =>
      rhs
      rw [div_mul_cancel₀ _ hd.ne']
    rw [b.denom]
    unfold slope
    field_simp
    ring
  rw [he] at h
  refine h.congr_fun fun i => ?_
  unfold col weight
  ring

theorem Param.cube_sum (j : ℕ) :
    HasSum (fun i : ℕ => (i:ℝ)^3 * col b.t j i) (cube b.t j) := by
  have ht := b.pos
  have h := ((moment3 (b.t*j)).add
    ((moment4 (b.t*j)).mul_left (slope b.t))).div_const (b.t * weight b.t (j+1))
  have he : ((b.t*j)^3 + 3*(b.t*j)^2 + b.t*j +
      slope b.t * ((b.t*j)^4+6*(b.t*j)^3+7*(b.t*j)^2+b.t*j))
      / (b.t * weight b.t (j+1)) = cube b.t j := by
    unfold cube bonus
    dsimp only
    have hd := mul_pos b.pos (b.weight_pos (j+1))
    rw [div_eq_iff hd.ne', add_mul]
    conv_rhs =>
      rhs
      try rw [mul_right_comm]
      rw [div_mul_cancel₀ _ hd.ne']
    rw [b.denom]
    unfold slope
    field_simp
    ring
  rw [he] at h
  refine h.congr_fun fun i => ?_
  unfold col weight
  ring

theorem Param.bonus_nn (j : ℕ) : 0 ≤ bonus b.t j :=
  div_nonneg (mul_nonneg (sub_nonneg.mpr b.small) (Nat.cast_nonneg _))
    (mul_pos b.pos (b.weight_pos _)).le

theorem Param.first_le (j : ℕ) : first b.t j ≤ j := by
  have hn := mul_nonneg (sub_nonneg.mpr b.small) (Nat.cast_nonneg (α:=ℝ) j)
  unfold first bonus
  rw [b.denom]
  linarith only [div_le_self hn (le_add_of_nonneg_right hn : (1:ℝ) ≤ 1+(1-b.t)*j)]

theorem Param.cube_le (j : ℕ) : cube b.t j ≤ ((j:ℝ)+1)^3-(2*j+1) := by
  have h₁ := b.first_le j
  have hx := mul_nonneg b.pos.le (Nat.cast_nonneg (α:=ℝ) j)
  have h₂ := b.bonus_nn j
  have h₃ : 0 ≤ first b.t j := add_nonneg hx h₂
  have h₄ : 0 ≤ (bonus b.t j)^2 * (3*(b.t*j)+3+bonus b.t j) := by positivity
  unfold first at h₁ h₃
  have h₅ := pow_le_pow_left₀ h₃ h₁ 3
  have h₆ := pow_le_pow_left₀ h₃ h₁ 2
  unfold cube
  dsimp only
  linarith only [h₁,h₄,h₅,h₆]

def psi (i : ℕ) := (i:ℝ)/(i+1)

theorem psi_nn (i : ℕ) : 0 ≤ psi i := by unfold psi; positivity

theorem psi_le (i : ℕ) : psi i ≤ 1 :=
  (div_le_one (by positivity)).mpr (by linarith)

theorem psi_tangent (i j : ℕ) :
    psi i ≤ psi j + ((i:ℝ)-j)/((j:ℝ)+1)^2 := by
  unfold psi
  field_simp
  nlinarith [sq_nonneg ((i:ℝ)-j)]

end TetrationEnergy.Single.RealFixed

import TetrationEnergy.Single.Above.Family
import TetrationEnergy.Single.Above.Chain

/-! The exponential of a quartic gives a positive derivative with matching endpoint data. -/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Above
open Real Set Filter Topology


variable {L u d x : ℝ}

def profile (L u d x : ℝ) : Data :=
  ⟨(d-log L)/L + 2*d/L * area u d x, 2*d/L * exp (d*shape u x),
    d*slope u x, d*bend u x⟩

theorem profile_regular (hl : 0 < L) (hd : 0 < d) (u x : ℝ) :
    Regular (profile L u d) x := by
  have hv := ((area_deriv u d x).const_mul (2*d/L)).const_add ((d-log L)/L)
  have hs := (((shape_deriv u x).const_mul d).exp).const_mul (2*d/L)
  refine ⟨mul_pos (by positivity) (exp_pos _),hv,?_,(slope_deriv u x).const_mul d,?_⟩
  · simp only [profile]
    rw [mul_assoc (2*d/L)]
    exact hs
  · simp only [profile,bend]
    fun_prop

theorem profile_zero (L u d : ℝ) :
    profile L u d 0 = ⟨(d-log L)/L, 2*d/L, 0, d*(2+2*u)⟩ := by
  have he : bend u 0 = 2+2*u := by unfold bend; ring
  simp [profile,area,slope,shape,he]

theorem profile_one (hl : 0 < L) (he : balance u d = log L) :
    profile L u d 1 = push L (profile L u d 0) := by
  have hv : exp (L*((d-log L)/L)) = exp d / L := by
    rw [mul_div_cancel₀ _ hl.ne',exp_sub,exp_log hl]
  rw [profile_zero]
  simp only [push,profile,hv,shape,slope,bend,Data.mk.injEq]
  unfold balance at he
  constructor
  · rw [← mul_div_right_comm,← add_div,div_left_inj' hl.ne']
    linarith only [he]
  · simp only [one_pow,sub_self,zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero,zero_mul,add_zero,mul_one]
    refine ⟨?_,?_,?_⟩ <;> field_simp <;> ring

def makeSeed (hl : 0 < L) (hu : u ∈ Icc (0:ℝ) 1) (hd : 0 < d)
    (he : balance u d = log L) : Seed L where
  w := profile L u d
  reg := fun x _ => profile_regular hl hd u x
  glue := profile_one hl he
  zero := by rw [profile_zero]
  positive := fun x _ => mul_pos hd (bend_pos hu x)

end TetrationEnergy.Single.Above

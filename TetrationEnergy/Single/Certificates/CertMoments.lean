import TetrationEnergy.Single.Certificates.CertThird

/-! Factorial moments for the two fitted polynomials. The degree-31
coefficients enter this analytic bound just once for each base. -/

set_option autoImplicit false
namespace TetrationEnergy.Single.Fixed.Cert
open Real
open Complex (I)

noncomputable section

def dd (l : Pairs) (z : ℂ) : ℂ :=
  match l with
  | [] => 0
  | (u,v)::r => 2*((u:ℂ)+(v:ℂ)*I*z+Pairs.poly r z) +
    4*z*((v:ℂ)*I+Pairs.dpoly r z) + z^2*dd r z

def ddd (l : Pairs) (z : ℂ) : ℂ :=
  match l with
  | [] => 0
  | (_,v)::r => 6*((v:ℂ)*I+Pairs.dpoly r z) + 6*z*dd r z + z^2*ddd r z

def secondMoment : Pairs → ℤ
  | [] => 0
  | (u,v)::r => 2*(|u|+|v|+Pairs.mass r)+4*(|v|+Pairs.weight r)+secondMoment r

def thirdMoment : Pairs → ℤ
  | [] => 0
  | (_,v)::r => 6*(|v|+Pairs.weight r)+6*secondMoment r+thirdMoment r

private theorem dd_ok (l : Pairs) (z : ℂ) : HasDerivAt (Pairs.dpoly l) (dd l z) z := by
  induction l with
  | nil => simpa [Pairs.dpoly,dd] using hasDerivAt_const z (0:ℂ)
  | cons w l ih =>
    rcases w with ⟨u,v⟩
    have hf := (((hasDerivAt_id' z).const_mul ((v:ℂ)*I)).const_add (u:ℂ)).fun_add
      (Pairs.derivative l z)
    have hx := ((hasDerivAt_id' z).const_mul 2).fun_mul hf
    have hy := ((hasDerivAt_id' z).pow 2).fun_mul (ih.const_add ((v:ℂ)*I))
    refine (hx.fun_add hy).congr_deriv ?_
    simp only [dd,Pi.pow_apply]
    ring

private theorem ddd_ok (l : Pairs) (z : ℂ) : HasDerivAt (dd l) (ddd l z) z := by
  induction l with
  | nil => simpa [dd,ddd] using hasDerivAt_const z (0:ℂ)
  | cons w l ih =>
    rcases w with ⟨u,v⟩
    have hf := (((hasDerivAt_id' z).const_mul ((v:ℂ)*I)).const_add (u:ℂ)).fun_add
      (Pairs.derivative l z)
    have hx := ((hasDerivAt_id' z).const_mul 4).fun_mul ((dd_ok l z).const_add ((v:ℂ)*I))
    have hy := ((hasDerivAt_id' z).pow 2).fun_mul ih
    refine (((hf.const_mul 2).fun_add hx).fun_add hy).congr_deriv ?_
    simp only [ddd,Pi.pow_apply]
    ring

private theorem moment_bounds (l : Pairs) {z : ℂ} (hz : ‖z‖ = 1) :
    ‖dd l z‖ ≤ (secondMoment l:ℝ) ∧ ‖ddd l z‖ ≤ (thirdMoment l:ℝ) := by
  induction l with
  | nil => simp [dd,ddd,secondMoment,thirdMoment]
  | cons w l ih =>
    rcases w with ⟨u,v⟩
    have hf : ‖(u:ℂ)+(v:ℂ)*I*z + Pairs.poly l z‖ ≤
        |(u:ℝ)|+|(v:ℝ)|+(Pairs.mass l:ℝ) := by
      refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans ?_)
        (Pairs.bounded l hz.le).1)
      simp only [norm_mul,hz,Complex.norm_I,mul_one,Complex.norm_intCast]
      exact le_rfl
    have hg : ‖(v:ℂ)*I + Pairs.dpoly l z‖ ≤ |(v:ℝ)|+(Pairs.weight l:ℝ) := by
      refine (norm_add_le _ _).trans (add_le_add ?_ (Pairs.bounded l hz.le).2)
      simp only [norm_mul,Complex.norm_I,mul_one,Complex.norm_intCast]
      exact le_rfl
    simp only [dd,ddd,secondMoment,thirdMoment,Int.cast_add,Int.cast_mul,Int.cast_abs,
      Int.cast_ofNat]
    constructor
    · refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans ?_) ?_)
      · simp only [norm_mul,hz,Complex.norm_ofNat,mul_one]
        exact add_le_add (mul_le_mul_of_nonneg_left hf (by norm_num))
          (mul_le_mul_of_nonneg_left hg (by norm_num))
      · simpa only [norm_mul,norm_pow,hz,one_pow,one_mul] using ih.1
    · refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans ?_) ?_)
      · simp only [norm_mul,hz,Complex.norm_ofNat,mul_one]
        exact add_le_add (mul_le_mul_of_nonneg_left hg (by norm_num))
          (mul_le_mul_of_nonneg_left ih.1 (by norm_num))
      · simpa only [norm_mul,norm_pow,hz,one_pow,one_mul] using ih.2

def bThird (L : ℝ) (l : Pairs) : Third (B L l) where
  d z := (C₁ L l : ℂ)*I + Pairs.dpoly l z / 10^11
  e z := dd l z / 10^11
  t z := ddd l z / 10^11
  first := B_deriv L l
  second z := ((dd_ok l z).div_const ((10:ℂ)^11)).const_add ((C₁ L l : ℂ)*I)
  third z := (ddd_ok l z).div_const ((10:ℂ)^11)

structure Moments (l : Pairs) : Prop where
  second : secondMoment l ≤ 55000000000
  third : thirdMoment l ≤ 770000000000

theorem momentsTwo : Moments dataTwo := by constructor <;> decide +kernel

theorem momentsE : Moments dataE := by constructor <;> decide +kernel

theorem bThird_bound {L r A : ℝ} {l : Pairs} (h : Fit L l r A) (hm : Moments l)
    {z : ℂ} (hz : ‖z‖ = 1) : (bThird L l).Bound z 0.16 0.55 7.7 := by
  have hn := moment_bounds l hz
  constructor
  · rw [← (bThird L l).first_eq]
    exact (h.derivative_bound hz.le).le
  · change ‖dd l z / 10^11‖ ≤ _
    rw [norm_div,norm_pow,Complex.norm_ofNat,div_le_iff₀ (by norm_num)]
    exact hn.1.trans ((show (secondMoment l:ℝ) ≤ 55000000000 by exact_mod_cast hm.second).trans
      (by norm_num))
  · change ‖ddd l z / 10^11‖ ≤ _
    rw [norm_div,norm_pow,Complex.norm_ofNat,div_le_iff₀ (by norm_num)]
    exact hn.2.trans ((show (thirdMoment l:ℝ) ≤ 770000000000 by exact_mod_cast hm.third).trans
      (by norm_num))

end

end TetrationEnergy.Single.Fixed.Cert


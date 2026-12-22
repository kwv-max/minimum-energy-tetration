import TetrationEnergy.Single.Contour.ContourTiltParams
import TetrationEnergy.Single.Contour.ContourEnd

/-!
# Explicit scalar margins at the four-unit cutoff

These are the numerical form of A16 and the bound on the horizontal
tail. The estimate applies to every point of the unit segment. The
constructed contour also works at five units by the signed height and
slope bounds in ContourAxis.
-/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Contour
open Set Real Fixed
open Complex (I)
variable {T d m Y D A a b μ L M H R κ ε p : ℝ}

def allowance (T d m Y M₂ M₃ : ℝ) :=
  principalClearance T d m Y - 4*M₃/(3*d) -
    4*(M₂/2 * max 0 (cos T/sin T) + 4^2*M₂^2/8 + M₂^2/(4*d^2))

theorem SignedData.allowance_lower (s : SignedData T d m Y D A a b μ) :
    μ ≤ allowance T d m Y (2*a) (6*b) := by
  have hT := max_le s.nonneg s.cot_upper
  have hp := zero_lt_one.trans_le s.lower
  have ha := s.pos_a
  have hd := hp.trans_le s.slope
  have hq := pow_le_pow_left₀ (div_nonneg ha hd.le)
    (div_le_div_of_nonneg_left ha hp s.slope) 2
  have hm := mul_le_mul_of_nonneg_right hT ha
  have he := s.margin
  rw [pow_two] at hq
  unfold allowance
  rw [show 4*(6*b)/(3*d) = 8*b/d by ring,show (2*a)^2/(4*d^2) = (a/d)^2 by ring]
  unfold poleLoss at he
  linarith only [he,hm,hq]

theorem allowance_two (hT : T ∈ Icc 1.294 1.319) (hd : 1.208 ≤ d) :
    0.070 < allowance T d (Fixed.m (log 2)) (Fixed.Y (log 2)) 0.029 0.025 := by
  have h := (signed_two hT hd).allowance_lower
  rw [show (2:ℝ)*0.0145 = 0.029 by norm_num,show (6:ℝ)*(0.025/6) = 0.025 by norm_num] at h
  exact lt_of_lt_of_le (by norm_num) h

theorem allowance_e (hT : T ∈ Icc 1.649 1.713) (hd : 1.280 ≤ d) :
    0.079 < allowance T d (Fixed.m 1) (Fixed.Y 1) 0.056 0.057 := by
  have h := (signed_e hT hd).allowance_lower
  rw [show (2:ℝ)*0.028 = 0.056 by norm_num,show (6:ℝ)*0.0095 = 0.057 by norm_num] at h
  exact lt_of_lt_of_le (by norm_num) h

def TailMargin (L κ ε : ℝ) : Prop :=
  ∀ p ∈ Icc (0:ℝ) 1, ‖P L - (p:ℂ)‖ + 2*Fixed.Y L/(exp 4-1) < κ - ε

private theorem exp_four : (2.718:ℝ)^4 ≤ exp 4 := by
  rw [show (4:ℝ) = (↑(4:ℕ) : ℝ)*1 by norm_num,exp_nat_mul]
  exact pow_le_pow_left₀ (by norm_num) (le_trans (by norm_num) exp_one_gt_d9.le) 4

private theorem tail_bound (hm : Fixed.m L ≤ M) (hm' : 1-Fixed.m L ≤ M)
    (hy : 0 < Fixed.Y L) (hY : Fixed.Y L ≤ H)
    (hr : 0 ≤ R) (hR : M^2 + H^2 ≤ R^2)
    (hk : R + 2*H/((2.718:ℝ)^4-1) < κ - ε) : TailMargin L κ ε := by
  intro p hp
  have he : |Fixed.m L-p| ≤ M := by
    rw [abs_le]
    constructor <;> linarith only [hm,hm',hp.1,hp.2]
  have hn : ‖P L - (p:ℂ)‖ ≤ R := by
    apply le_of_sq_le_sq _ hr
    rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply,P_eq]
    simp only [Complex.sub_re,Complex.sub_im,Complex.add_re,Complex.add_im,Complex.I_mul_re,
      Complex.I_mul_im,Complex.ofReal_im,Complex.ofReal_re,neg_zero,add_zero,zero_add,sub_zero]
    have hh := pow_le_pow_left₀ (abs_nonneg _) he 2
    rw [sq_abs] at hh
    linarith only [hh,pow_le_pow_left₀ hy.le hY 2,hR]
  apply lt_of_le_of_lt (add_le_add hn ?_) hk
  have hH := hy.trans_le hY
  exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hY zero_le_two)
    (by norm_num) (sub_le_sub exp_four le_rfl)

theorem tailMargin_two (hκ : 1.948 < κ) : TailMargin (log 2) κ 0.118 := by
  apply tail_bound (M := 0.82467856) (R := 1.7712) two_m.hi
    (by linarith only [two_m.lo]) two_Y.positive two_Y.hi (by norm_num) (by norm_num)
  linarith only [hκ]

theorem tailMargin_e (hκ : 1.711 < κ) : TailMargin 1 κ 0.160 := by
  apply tail_bound (M := 0.68186850) (R := 1.50105)
    (by linarith only [e_m.hi]) (by linarith only [e_m.lo])
    e_Y.positive e_Y.hi (by norm_num) (by norm_num)
  linarith only [hκ]

theorem coordinate_four {z : ℂ} (hy : 0 < Fixed.Y L) (hz : z.re ≤ -4) :
    ‖J₀ L z-P L‖ ≤ 2*Fixed.Y L/(exp 4-1) := by
  have hu : 0 < exp 4-1 := sub_pos.mpr (one_lt_exp_iff.mpr (by norm_num))
  have he : ‖Complex.exp z‖ * exp 4 ≤ 1 := by
    rw [Complex.norm_exp,← exp_add,exp_le_one_iff]
    linarith only [hz]
  have ht : ‖Complex.exp z‖ < 1 := by
    rw [Complex.norm_exp,exp_lt_one_iff]
    linarith only [hz]
  have hd : 1-‖Complex.exp z‖ ≤ ‖1+Complex.exp z‖ := by
    simpa using norm_sub_norm_le (1:ℂ) (-Complex.exp z)
  have hp := (sub_pos.mpr ht).trans_le hd
  have hn := norm_pos_iff.mp hp
  have hj : J₀ L z - P L = (-2*I*(Fixed.Y L:ℂ))*Complex.exp z / (1+Complex.exp z) := by
    rw [coordinate_eq _ hn,conjP_eq,P_eq,div_sub' hn]
    congr 1
    ring
  rw [hj,norm_div,div_le_div_iff₀ hp hu,norm_mul,norm_mul,norm_mul,norm_neg,
    Complex.norm_ofNat,Complex.norm_I,Complex.norm_real,norm_of_nonneg hy.le]
  linarith only [mul_le_mul_of_nonneg_left he hy.le,mul_le_mul_of_nonneg_left hd hy.le]

theorem TailMargin.coordinate {z : ℂ} (h : TailMargin L κ ε) (hy : 0 < Fixed.Y L)
    (hz : z.re ≤ -4) (hp : p ∈ Icc (0:ℝ) 1) : ‖J₀ L z - (p:ℂ)‖ < κ - ε := by
  linarith only [coordinate_four hy hz, h p hp,
    norm_sub_le_norm_sub_add_norm_sub (J₀ L z) (P L) (p:ℂ)]

end TetrationEnergy.Single.Contour

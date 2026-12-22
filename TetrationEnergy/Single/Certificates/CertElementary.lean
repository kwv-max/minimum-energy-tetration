import TetrationEnergy.Single.Certificates.CertBall

/-! Short rational Horner series for the three transcendental operations.
Every error allowance is an absolute remainder bound over a full interval. -/

set_option autoImplicit false
namespace TetrationEnergy.Single.Fixed.Cert
open Real
open Complex (I)

namespace RBox

abbrev Coeff := List (ℤ × ℕ)

def poly (x : RBox) : Coeff → RBox
  | [] => exactInt 0
  | (a,b)::l => (rat a b).add (x.mul (poly x l))

noncomputable def value (x : ℝ) : Coeff → ℝ
  | [] => 0
  | (a,b)::l => a / b + x*value x l

variable {u : RBox} {x : ℝ}

theorem Holds.poly (h : u.Holds x) (l : Coeff) : (u.poly l).Holds (value x l) := by
  induction l with
  | nil => simpa [RBox.poly,value] using exactInt_ok 0
  | cons w l ih =>
    rcases w with ⟨a,b⟩
    have hb : (rat a b).Holds (a/b) := by
      rcases b.eq_zero_or_pos with rfl | hb
      · simp [Holds,rat]
      exact rat_ok a hb
    exact hb.add (h.mul ih)

private def expCoeffs : Coeff :=
  [(1,1),(1,1),(1,2),(1,6),(1,24),(1,120),(1,720),(1,5040),
   (1,40320),(1,362880),(1,3628800),(1,39916800),(1,479001600),(1,6227020800)]

private def logCoeffs : Coeff :=
  [(0,1),(-1,1),(-1,2),(-1,3),(-1,4),(-1,5),(-1,6),(-1,7),(-1,8),(-1,9),
   (-1,10),(-1,11),(-1,12),(-1,13),(-1,14),(-1,15),(-1,16),(-1,17),(-1,18)]

private def cosCoeffs : Coeff :=
  [(1,1),(-1,2),(1,24),(-1,720),(1,40320),(-1,3628800),(1,479001600),(-1,87178291200)]

private def sincCoeffs : Coeff :=
  [(1,1),(-1,6),(1,120),(-1,5040),(1,362880),(-1,39916800),
   (1,6227020800),(-1,1307674368000)]

def exp16 (u : RBox) : RBox :=
  (((u.mul (rat 1 16)).poly expCoeffs).widen 2000).sq.sq.sq.sq

def logS (u : RBox) : RBox :=
  (((exactInt 1).sub u).poly logCoeffs).widen 20000

def cosS (u : RBox) : RBox := (u.sq.poly cosCoeffs).widen 2000

def sincS (u : RBox) : RBox := (u.sq.poly sincCoeffs).widen 2000

private theorem exp_error (hx : |x| ≤ 1) :
    |exp x - value x expCoeffs| ≤ (↑(2000:ℤ) : ℝ)/N := by
  have he := Real.exp_bound hx (by decide : 0 < 14)
  have hs : (∑ m ∈ Finset.range 14, x ^ m / m.factorial) = value x expCoeffs := by
    norm_num [Finset.sum_range_succ,Nat.factorial,value,expCoeffs]
    ring
  rw [hs] at he
  apply he.trans
  exact (mul_le_mul_of_nonneg_right (pow_le_one₀ (abs_nonneg _) hx)
    (by positivity)).trans (by norm_num [N,Nat.factorial])

theorem Holds.exp16 (h : u.Holds x) (hx : |x| ≤ 16) : u.exp16.Holds (exp x) := by
  have hu : (u.mul (rat 1 16)).Holds (x/16) := by
    simpa [div_eq_mul_inv] using h.mul (rat_ok 1 (by decide : 0 < 16))
  have ha : |x/16| ≤ 1 := by rw [abs_div]; norm_num; linarith
  have he := ((hu.poly expCoeffs).widen (exp_error ha)).sq.sq.sq.sq
  have ht : (((exp (x/16)^2)^2)^2)^2 = exp x := by
    rw [← pow_mul,← pow_mul,← pow_mul,← exp_nat_mul]
    norm_num
    ring
  rw [← ht]
  exact he

private theorem log_error (hx : |x| ≤ 0.30) :
    |log (1-x) - value x logCoeffs| ≤ (↑(20000:ℤ) : ℝ)/N := by
  have he := Real.abs_log_sub_add_sum_range_le (show |x| < 1 by linarith) 18
  have hs : (∑ i ∈ Finset.range 18, x^(i+1) / ((i:ℝ)+1)) = -value x logCoeffs := by
    norm_num [Finset.sum_range_succ,value,logCoeffs]
    ring
  rw [hs,neg_add_eq_sub] at he
  apply he.trans
  refine (div_le_div₀ (by positivity : 0 ≤ (0.30:ℝ)^(18+1:ℕ))
    (pow_le_pow_left₀ (abs_nonneg _) hx _) (by linarith)
    (show (0.70:ℝ) ≤ 1 - |x| by linarith)).trans ?_
  norm_num [N]

theorem Holds.logS (h : u.Holds x) (hl : 0.70 ≤ x) (hh : x ≤ 1) :
    u.logS.Holds (log x) := by
  have hu : ((exactInt 1).sub u).Holds (1-x) := by simpa using (exactInt_ok 1).sub h
  have he := (hu.poly logCoeffs).widen (log_error (show |1-x| ≤ 0.30 by
    rw [abs_le]; constructor <;> linarith))
  rwa [sub_sub_cancel] at he

set_option maxHeartbeats 1000000 in
private theorem circle_sum (x : ℝ) :
    (∑ n ∈ Finset.range 16, ((x : ℂ)*I)^n / n.factorial) =
      (value (x^2) cosCoeffs : ℂ) + (↑(x*value (x^2) sincCoeffs) : ℂ)*I := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, mul_pow]
  norm_num [value,cosCoeffs,sincCoeffs,Nat.factorial,Complex.I_sq,Complex.I_pow_three,
    Complex.I_pow_four,Complex.I_pow_eq_pow_mod 5,Complex.I_pow_eq_pow_mod 6,
    Complex.I_pow_eq_pow_mod 7,Complex.I_pow_eq_pow_mod 8,Complex.I_pow_eq_pow_mod 9,
    Complex.I_pow_eq_pow_mod 10,Complex.I_pow_eq_pow_mod 11,Complex.I_pow_eq_pow_mod 12,
    Complex.I_pow_eq_pow_mod 13,Complex.I_pow_eq_pow_mod 14,Complex.I_pow_eq_pow_mod 15]
  ring

private theorem circle_error (hl : 0 < x) (hh : x ≤ 1.34) :
    |cos x - value (x^2) cosCoeffs| ≤ (↑(2000:ℤ) : ℝ)/N ∧
    |sinc x - value (x^2) sincCoeffs| ≤ (↑(2000:ℤ) : ℝ)/N := by
  have hn : ‖(x : ℂ)*I‖ = x := by simp [abs_of_pos hl]
  have he := Complex.exp_bound' (x := (x : ℂ)*I) (n := 16)
    (by rw [hn]; norm_num; linarith)
  rw [hn,circle_sum] at he
  constructor
  · have hb : x^16 / (Nat.factorial 16 : ℝ)*2 ≤ (↑(2000:ℤ) : ℝ)/N := by
      calc
        _ ≤ (1.34:ℝ)^16 / (Nat.factorial 16 : ℝ)*2 := by gcongr
        _ ≤ _ := by norm_num [N,Nat.factorial]
    simpa using (Complex.abs_re_le_norm _).trans (he.trans hb)
  have hb : x^16 / (Nat.factorial 16 : ℝ)*2 ≤ (↑(2000:ℤ) : ℝ)/N*x := by
    rw [pow_succ, mul_div_right_comm, mul_right_comm _ x 2]
    apply mul_le_mul_of_nonneg_right _ hl.le
    calc
      _ ≤ (1.34:ℝ)^15 / (Nat.factorial 16 : ℝ)*2 := by gcongr
      _ ≤ _ := by norm_num [N,Nat.factorial]
  rw [sinc_of_ne_zero hl.ne',div_sub' hl.ne',abs_div,abs_of_pos hl,
    div_le_iff₀ hl]
  simpa using (Complex.abs_im_le_norm _).trans (he.trans hb)

theorem Holds.cosS (h : u.Holds x) (hl : 0 < x) (hh : x ≤ 1.34) :
    u.cosS.Holds (cos x) := (h.sq.poly cosCoeffs).widen (circle_error hl hh).1

theorem Holds.sincS (h : u.Holds x) (hl : 0 < x) (hh : x ≤ 1.34) :
    u.sincS.Holds (sinc x) := (h.sq.poly sincCoeffs).widen (circle_error hl hh).2

end RBox

end TetrationEnergy.Single.Fixed.Cert


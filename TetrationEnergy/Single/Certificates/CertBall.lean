import TetrationEnergy.Single.Fixed.FixedPanels

/-! Integer enclosures for the finite seam certificate. Only the integer
operations in the definitions below are run by the kernel on the mesh.
The theorems describe their semantics over the reals and complexes. -/

set_option autoImplicit false
namespace TetrationEnergy.Single.Fixed.Cert
open Real
open Complex (I)

def N : ℤ := 100000000000000

theorem Npos : 0 < N := by decide

theorem Npos' : 0 < (N : ℝ) := by exact_mod_cast Npos

private theorem rounded (a : ℤ) {b : ℤ} (h : 0 < b) :
    |(a : ℝ)/b - (↑(a/b) : ℝ)| ≤ 1 := by
  have hb : (0 : ℝ) < b := by exact_mod_cast h
  have hl : (↑(a/b) : ℝ) * b ≤ a := by exact_mod_cast Int.ediv_mul_le a h.ne'
  have hh : (a : ℝ) < (↑(a/b) + (1:ℝ)) * b := by
    exact_mod_cast Int.lt_ediv_add_one_mul_self a h
  rw [abs_of_nonneg (sub_nonneg.mpr ((le_div_iff₀ hb).mpr hl)),sub_le_iff_le_add',
    div_le_iff₀ hb]
  exact hh.le

structure RBox where
  mid : ℤ
  rad : ℤ

namespace RBox

def Holds (v : RBox) (x : ℝ) : Prop := |x*N-v.mid| ≤ v.rad

def exactInt (n : ℤ) : RBox := ⟨n*N,0⟩

def rat (a : ℤ) (b : ℕ) : RBox := ⟨a*N/b,1⟩

def neg (u : RBox) : RBox := ⟨-u.mid,u.rad⟩

def add (u v : RBox) : RBox := ⟨u.mid+v.mid,u.rad+v.rad⟩

def sub (u v : RBox) : RBox := ⟨u.mid-v.mid,u.rad+v.rad⟩

def mul (u v : RBox) : RBox :=
  ⟨u.mid*v.mid/N,(|u.mid| *v.rad+|v.mid| *u.rad+u.rad*v.rad)/N+2⟩

def sq (u : RBox) := u.mul u

/-- Reciprocal on the half-line [1/2,∞). Projecting the center to this
half-line keeps the operation total even for wide enclosures. -/
def recip (u : RBox) : RBox := ⟨N*N / max (N/2) u.mid,4*u.rad+1⟩

def widen (u : RBox) (r : ℤ) : RBox := ⟨u.mid,u.rad+r⟩

def mag (u : RBox) : ℤ := |u.mid|+u.rad

variable {u v : RBox} {x y : ℝ}

theorem exactInt_ok (n : ℤ) : (exactInt n).Holds n := by simp [Holds,exactInt]

theorem rat_ok (a : ℤ) {b : ℕ} (hb : 0 < b) : (rat a b).Holds (a/b) := by
  have h := rounded (a*N) (show (0 : ℤ) < b by exact_mod_cast hb)
  rw [Int.cast_mul,Int.cast_natCast] at h
  simpa only [Holds,rat,Int.cast_one,div_mul_eq_mul_div] using h

theorem Holds.rad_nonneg (h : u.Holds x) : 0 ≤ (u.rad : ℝ) := (abs_nonneg _).trans h

theorem Holds.mag (h : u.Holds x) : |x| *N ≤ (u.mag : ℝ) := by
  rw [RBox.mag,Int.cast_add,Int.cast_abs,← abs_of_pos Npos',← abs_mul]
  have ht := abs_sub_abs_le_abs_sub (x*N) (u.mid : ℝ)
  linarith only [ht,show |x*N-(u.mid:ℝ)| ≤ u.rad from h]

theorem Holds.neg (h : u.Holds x) : u.neg.Holds (-x) := by
  unfold Holds at *
  simp only [RBox.neg,Int.cast_neg,neg_mul,neg_sub_neg,abs_sub_comm (u.mid:ℝ)]
  exact h

theorem Holds.add (h : u.Holds x) (k : v.Holds y) : (u.add v).Holds (x+y) := by
  simp only [Holds,RBox.add,Int.cast_add]
  rw [show (x+y)*N-((u.mid:ℝ)+v.mid) = (x*N-u.mid)+(y*N-v.mid) by ring]
  exact (abs_add_le _ _).trans (add_le_add h k)

theorem Holds.sub (h : u.Holds x) (k : v.Holds y) : (u.sub v).Holds (x-y) := by
  exact h.add k.neg

theorem Holds.widen (h : u.Holds x) {r : ℤ} (he : |y-x| ≤ (r : ℝ)/N) :
    (u.widen r).Holds y := by
  simp only [Holds,RBox.widen,Int.cast_add]
  have he' := (le_div_iff₀ Npos').mp he
  rw [← abs_of_pos Npos',← abs_mul] at he'
  rw [show y*N-u.mid = (x*N-u.mid)+(y-x)*N by ring]
  exact (abs_add_le _ _).trans (add_le_add h he')

theorem Holds.mul (h : u.Holds x) (k : v.Holds y) : (u.mul v).Holds (x*y) := by
  let t := |u.mid| *v.rad+|v.mid| *u.rad+u.rad*v.rad
  have hp : |(x*N)*(y*N) - (u.mid:ℝ)*v.mid| ≤ t := by
    rw [show (x*N)*(y*N) - (u.mid:ℝ)*v.mid =
        u.mid*(y*N-v.mid)+v.mid*(x*N-u.mid)+(x*N-u.mid)*(y*N-v.mid) by ring]
    apply (abs_add_le _ _).trans
    unfold t
    push_cast
    rw [abs_mul (x*N-u.mid)]
    refine add_le_add ((abs_add_le _ _).trans ?_) (mul_le_mul h k (abs_nonneg _) h.rad_nonneg)
    rw [abs_mul,abs_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left k (abs_nonneg _))
      (mul_le_mul_of_nonneg_left h (abs_nonneg _))
  have he := rounded (u.mid*v.mid) Npos
  rw [Int.cast_mul] at he
  have ht := (abs_le.mp (rounded t Npos)).2
  simp only [Holds,RBox.mul,Int.cast_add,Int.cast_ofNat]
  have hu : |x*y*N-(u.mid:ℝ)*v.mid/N| ≤ (t:ℝ)/N := by
    rw [show x*y*N = (x*N*(y*N))/N by field_simp [Npos'.ne'],
      ← sub_div,abs_div,abs_of_pos Npos']
    exact div_le_div_of_nonneg_right hp Npos'.le
  apply (abs_sub_le _ ((u.mid:ℝ)*v.mid/N) _).trans
  exact (add_le_add hu he).trans (by change (t:ℝ)/N+1 ≤ (↑(t/N):ℝ)+2; linarith only [ht])

theorem Holds.sq (h : u.Holds x) : u.sq.Holds (x^2) := by rw [pow_two]; exact h.mul h

theorem Holds.recip (h : u.Holds x) (hx : 1/2 ≤ x) : u.recip.Holds x⁻¹ := by
  let m := max (N/2) u.mid
  have hp : 0 < m := lt_of_lt_of_le (by decide : 0 < N/2) (le_max_left _ _)
  have hm : (m : ℝ) = max ((N:ℝ)/2) (u.mid:ℝ) := by
    unfold m
    rw [Int.cast_max,show ((↑(N/2) : ℝ)) = (N:ℝ)/2 by norm_num [N]]
  have hu : (N:ℝ)/2 ≤ m := hm.symm ▸ le_max_left _ _
  have ht : |x*N-m| ≤ (u.rad:ℝ) := by
    rw [hm]
    rcases le_total ((N:ℝ)/2) (u.mid:ℝ) with hq|hq
    · rwa [max_eq_right hq]
    rw [max_eq_left hq,abs_of_nonneg (by linarith only [mul_le_mul_of_nonneg_right hx Npos'.le] :
      0 ≤ x*N-(N:ℝ)/2)]
    exact (sub_le_sub_left hq _).trans (abs_le.mp h).2
  have hx' : 0 < x := lt_of_lt_of_le (by norm_num) hx
  have hm' : (0 : ℝ) < m := by exact_mod_cast hp
  have he : |x⁻¹*N-(N:ℝ)*N/m| ≤ 4*u.rad := by
    rw [show x⁻¹*N-(N:ℝ)*N/m = (m-x*N)*N/(x*m) by field_simp,
      abs_div,abs_mul,abs_sub_comm,abs_of_pos Npos',abs_of_pos (mul_pos hx' hm'),
      div_le_iff₀ (mul_pos hx' hm')]
    have hl : (N:ℝ) ≤ 4*(x*m) := by
      linarith only [mul_le_mul hx hu (half_pos Npos').le hx'.le]
    exact (mul_le_mul ht hl Npos'.le h.rad_nonneg).trans_eq (by ring)
  have hr := rounded (N*N) hp
  rw [Int.cast_mul] at hr
  simp only [Holds,RBox.recip,Int.cast_add,Int.cast_mul,Int.cast_ofNat,Int.cast_one]
  exact (abs_sub_le _ ((N:ℝ)*N/m) _).trans (add_le_add he hr)

end RBox

structure CBox where
  re : RBox
  im : RBox

namespace CBox

def Holds (u : CBox) (z : ℂ) : Prop := u.re.Holds z.re ∧ u.im.Holds z.im

def real (x : RBox) : CBox := ⟨x,.exactInt 0⟩
def neg (u : CBox) : CBox := ⟨u.re.neg,u.im.neg⟩
def mulI (u : CBox) : CBox := ⟨u.im.neg,u.re⟩
def add (u v : CBox) : CBox := ⟨u.re.add v.re,u.im.add v.im⟩
def sub (u v : CBox) : CBox := ⟨u.re.sub v.re,u.im.sub v.im⟩
def scale (u : CBox) (t : RBox) : CBox := ⟨u.re.mul t,u.im.mul t⟩
def mul (u v : CBox) : CBox :=
  ⟨(u.re.mul v.re).sub (u.im.mul v.im),(u.re.mul v.im).add (u.im.mul v.re)⟩
def magSq (u : CBox) : ℤ := u.re.mag*u.re.mag + u.im.mag*u.im.mag

variable {u v : CBox} {z w : ℂ} {t : RBox} {x : ℝ}

theorem real_ok (h : t.Holds x) : (real t).Holds x := by
  exact ⟨h,by simpa [real] using RBox.exactInt_ok 0⟩

theorem Holds.neg (h : u.Holds z) : u.neg.Holds (-z) := ⟨h.1.neg,h.2.neg⟩

theorem Holds.mulI (h : u.Holds z) : u.mulI.Holds (z*I) := by
  simpa only [CBox.Holds,CBox.mulI,Complex.mul_I_re,Complex.mul_I_im] using
    And.intro h.2.neg h.1

theorem Holds.add (h : u.Holds z) (k : v.Holds w) : (u.add v).Holds (z+w) :=
  ⟨h.1.add k.1,h.2.add k.2⟩

theorem Holds.sub (h : u.Holds z) (k : v.Holds w) : (u.sub v).Holds (z-w) :=
  ⟨h.1.sub k.1,h.2.sub k.2⟩

theorem Holds.scale (h : u.Holds z) (k : t.Holds x) : (u.scale t).Holds (z*x) := by
  simpa only [CBox.Holds,CBox.scale,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,
    Complex.ofReal_im,mul_zero,sub_zero,zero_add] using And.intro (h.1.mul k) (h.2.mul k)

theorem Holds.mul (h : u.Holds z) (k : v.Holds w) : (u.mul v).Holds (z*w) :=
  ⟨(h.1.mul k.1).sub (h.2.mul k.2),(h.1.mul k.2).add (h.2.mul k.1)⟩

theorem Holds.magSq (h : u.Holds z) : (‖z‖ * N)^2 ≤ (u.magSq:ℝ) := by
  have hl := pow_le_pow_left₀ (mul_nonneg (abs_nonneg _) Npos'.le) h.1.mag 2
  have hh := pow_le_pow_left₀ (mul_nonneg (abs_nonneg _) Npos'.le) h.2.mag 2
  rw [mul_pow,sq_abs] at hl hh
  rw [mul_pow,Complex.sq_norm,Complex.normSq_apply,CBox.magSq]
  push_cast
  linarith only [hl,hh]

end CBox

end TetrationEnergy.Single.Fixed.Cert


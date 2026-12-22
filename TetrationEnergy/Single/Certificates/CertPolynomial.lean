import TetrationEnergy.Single.Certificates.CertConstants

/-! A simultaneous evaluation of the fitted polynomial and its derivative.
The constant term cancels in the jump and needs no numerical approximation. -/

set_option autoImplicit false
namespace TetrationEnergy.Single.Fixed.Cert
open Real
open Complex (I)

structure Jet where
  val : CBox
  der : CBox

def horner (z : CBox) : Pairs → Jet
  | [] => ⟨.real (.exactInt 0),.real (.exactInt 0)⟩
  | (u,v)::l =>
    let w := horner z l
    let q := (CBox.real (.exactInt v)).mulI
    let f := ((CBox.real (.exactInt u)).add (q.mul z)).add w.val
    let zz := z.mul z
    ⟨zz.mul f,(((CBox.real (.exactInt 2)).mul z).mul f).add (zz.mul (q.add w.der))⟩

def fitted (z : CBox) (c : RBox) (l : Pairs) : Jet :=
  let w := horner z l
  let q := (CBox.real c).mulI
  let d : RBox := ⟨1000,0⟩
  ⟨(q.mul z).add (w.val.scale d),q.add (w.der.scale d)⟩

private theorem int_ok (n : ℤ) : (CBox.real (.exactInt n)).Holds n := by
  simpa only [Complex.ofReal_intCast] using CBox.real_ok (RBox.exactInt_ok n)

theorem horner_ok {z : CBox} {x : ℂ} (h : z.Holds x) (l : Pairs) :
    (horner z l).val.Holds (Pairs.poly l x) ∧
    (horner z l).der.Holds (Pairs.dpoly l x) := by
  induction l with
  | nil => simpa [horner,Pairs.poly,Pairs.dpoly] using And.intro (int_ok 0) (int_ok 0)
  | cons a l ih =>
    rcases a with ⟨u,v⟩
    have hq := (int_ok v).mulI
    have hf := ((int_ok u).add (hq.mul h)).add ih.1
    have h₂ : (CBox.real (.exactInt 2)).Holds 2 := by simpa using int_ok 2
    rw [Pairs.poly,Pairs.dpoly,pow_two]
    exact ⟨(h.mul h).mul hf,((h₂.mul h).mul hf).add ((h.mul h).mul (hq.add ih.2))⟩

theorem B_deriv (L : ℝ) (l : Pairs) (x : ℂ) :
    HasDerivAt (B L l) ((C₁ L l : ℂ)*I + Pairs.dpoly l x / 10^11) x := by
  have hd := (((hasDerivAt_id' x).const_mul ((C₁ L l : ℂ)*I)).const_add
    (C₀ L l : ℂ)).fun_add ((Pairs.derivative l x).div_const ((10:ℂ)^11))
  exact hd.congr_deriv (by rw [mul_one])

theorem fitted_ok {z : CBox} {x : ℂ} (h : z.Holds x)
    {c : RBox} {L : ℝ} {l : Pairs} (hc : c.Holds (C₁ L l)) :
    (fitted z c l).val.Holds (B L l x - C₀ L l) ∧
    (fitted z c l).der.Holds (deriv (B L l) x) := by
  have hd : RBox.Holds ⟨1000,0⟩ ((10^11:ℝ)⁻¹) := by norm_num [RBox.Holds,N]
  have hq := (CBox.real_ok hc).mulI
  obtain ⟨hv,hw⟩ := horner_ok h l
  have ha := (hq.mul h).add (hv.scale hd)
  have hb := hq.add (hw.scale hd)
  push_cast at ha hb
  rw [(B_deriv L l x).deriv,B,add_assoc,add_sub_cancel_left,div_eq_mul_inv,div_eq_mul_inv]
  exact ⟨ha,hb⟩

end TetrationEnergy.Single.Fixed.Cert


import TetrationEnergy.Single.Certificates.CertGlue

/-! The complex residual and its derivative at a mesh point. -/

set_option autoImplicit false
namespace TetrationEnergy.Single.Fixed.Cert
open Real
open Complex (I)

open Set

def arc (q : CBox) (u : RBox) : Jet :=
  let y := u.neg.exp16
  let w := ((RBox.exactInt 1).add y.sq).recip
  let s := ((RBox.exactInt 2).mul y).mul w
  let r := ((RBox.exactInt 1).sub y.sq).mul w
  let z := (CBox.real r).add (q.scale s)
  ⟨z,(q.neg.mul z).scale s⟩

private theorem arc_ok {q : CBox} {p : ℂ} {u : RBox} {x : ℝ} (hq : q.Holds p)
    (hp : p = I ∨ p = -I) (hu : u.Holds x) (hx : |x| ≤ 16) :
    (arc q u).val.Holds (arcPoint p x) ∧ (arc q u).der.Holds (deriv (arcPoint p) x) := by
  have hy := hu.neg.exp16 (by rwa [abs_neg])
  have hw := (one_ok.add hy.sq).recip (by linarith only [sq_nonneg (exp (-x))])
  have hs := (two_ok.mul hy).mul hw
  have hr := (one_ok.sub hy.sq).mul hw
  have he : 2 * exp (-x) * (1 + exp (-x)^2)⁻¹ = (cosh x)⁻¹ := by
    rw [cosh_eq,exp_neg]
    field_simp
  have hf : (1-exp (-x)^2)*(1+exp (-x)^2)⁻¹ = sinh x / cosh x := by
    rw [cosh_eq,sinh_eq,exp_neg]
    field_simp
  rw [he] at hs
  rw [hf] at hr
  have hz : (arc q u).val.Holds (arcPoint p x) := by
    have hv := (CBox.real_ok hr).add (hq.scale hs)
    rw [arcPoint,add_div,div_eq_mul_inv p]
    rw [Complex.ofReal_div,Complex.ofReal_inv] at hv
    exact hv
  rw [(arcPoint_deriv hp x).deriv,div_eq_mul_inv]
  have hv := (hq.neg.mul hz).scale hs
  rw [Complex.ofReal_inv] at hv
  exact ⟨hz,hv⟩

def edge (m : Params) (l : Pairs) (q : CBox) (t s : RBox) : Jet :=
  let v := arc q t
  let w := fitted v.val m.linear l
  ⟨w.val,(v.der.scale s).mul w.der⟩

variable {L : ℝ} {m : Params} {l : Pairs} {t : RBox} {x : ℝ}

private theorem edge_ok (hm : m.Valid L l)
    {q : CBox} {p : ℂ} (hq : q.Holds p) (hp : p = I ∨ p = -I)
    {f : ℝ → ℝ} {d : ℝ} {s : RBox} (hf : HasDerivAt f d x)
    (ht : t.Holds (f x)) (hs : s.Holds d) (hh : |f x| ≤ 16) :
    (edge m l q t s).val.Holds (B L l (arcPoint p (f x)) - C₀ L l) ∧
    ∃ c : ℂ, HasDerivAt (fun y => B L l (arcPoint p (f y))) c x ∧
      (edge m l q t s).der.Holds c := by
  obtain ⟨hv,hd⟩ := arc_ok hq hp ht hh
  obtain ⟨hb,hb'⟩ := fitted_ok hv hm.linear
  have h₁ := (arcPoint_deriv hp (f x)).differentiableAt.hasDerivAt.scomp x hf
  have h₂ := (B_deriv L l (arcPoint p (f x))).differentiableAt.hasDerivAt.scomp x h₁
  refine ⟨hb,_,h₂,?_⟩
  rw [smul_eq_mul,Complex.real_smul,mul_comm (d:ℂ)]
  exact (hd.scale hs).mul hb'

def point (m : Params) (l : Pairs) (t : RBox) : Jet :=
  let v := glue m t
  let i := (CBox.real (.exactInt 1)).mulI
  let u := edge m l i (m.alpha.mul t) m.alpha
  let w := edge m l i.neg (m.alpha.mul v.arg) (m.alpha.mul v.speed)
  ⟨(u.val.sub w.val).add (.real v.jump),(u.der.sub w.der).add (.real v.slope)⟩

theorem point_ok (h : Certificate L) (hm : m.Valid L l) (ht : t.Holds x)
    (hx : x ∈ Icc (0:ℝ) 16) :
    (point m l t).val.Holds (E L l x) ∧
    (point m l t).der.Holds (deriv (E L l) x) := by
  have hx' : |x| ≤ 16 := by rw [abs_of_nonneg hx.1]; exact hx.2
  obtain ⟨hg,hd,hj,hj'⟩ := glue_ok h hm ht hx'
  have hα : |scale L| ≤ 0.64 := by
    rw [scale,abs_of_pos (lt_trans (by norm_num) h.strip.1)]
    exact h.strip.2.1.le
  have hg' : |g L x| ≤ 18 := by
    obtain ⟨h₀,h₁,_⟩ := h.seam_tail x
    have hp : exp (-x) ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr hx.1)
    rw [abs_le]
    constructor <;> linarith only [h₀,h₁,h.ell.1,h.ell.2,hx.1,hx.2,hp]
  have hi : ((CBox.real (.exactInt 1)).mulI).Holds I := by
    simpa using (CBox.real_ok one_ok).mulI
  have h₁ : HasDerivAt (fun x => scale L*x) (scale L) x := by
    simpa using (hasDerivAt_id' x).const_mul (scale L)
  have h₂ := (h.g_deriv x).differentiableAt.hasDerivAt.const_mul (scale L)
  obtain ⟨hv,du,hdu,hu⟩ := edge_ok hm hi (Or.inl rfl) h₁ (hm.alpha.mul ht) hm.alpha (by
    rw [abs_mul]
    exact (mul_le_mul hα hx' (abs_nonneg _) (by norm_num)).trans (by norm_num))
  obtain ⟨hw,dv,hdv,hv'⟩ := edge_ok hm hi.neg (Or.inr rfl) h₂ (hm.alpha.mul hg)
    (hm.alpha.mul hd) (by
      rw [abs_mul]
      exact (mul_le_mul hα hg' (abs_nonneg _) (by norm_num)).trans (by norm_num))
  have he : HasDerivAt (E L l) (du-dv+Jprime L x) x :=
    (hdu.fun_sub hdv).fun_add (h.J_deriv x).ofReal_comp
  rw [he.deriv]
  have ht' := (hv.sub hw).add (CBox.real_ok hj)
  rw [sub_sub_sub_cancel_right] at ht'
  exact ⟨ht',(hu.sub hv').add (CBox.real_ok hj')⟩

end TetrationEnergy.Single.Fixed.Cert


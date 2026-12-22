import TetrationEnergy.Single.Range.Node

/-! Rational tests on two endpoints give uniform bounds on an entire panel. -/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.RangeProof
open Real Set Fixed
open private TetrationEnergy.Single.Fixed.h_bounds TetrationEnergy.Single.Fixed.angle_upper
  TetrationEnergy.Single.Fixed.jump_upper from TetrationEnergy.Single.Welding.WeldInputs

structure InputOK (p : Row) (v w : Node) : Prop where
  left : p.t = v.x
  right : p.T = w.x
  ml : p.ml ≤ w.rl*w.cl
  mh : v.rh*v.ch ≤ p.mh
  yl : p.yl ≤ w.rl*w.sl
  yh : v.rh*v.sh ≤ p.yh
  angle : w.eh/(2*3.1415926535)/(1-p.T/(2*3.1415926535)) ≤ p.ang
  lpos : 0 ≤ 2*p.l
  lend : 2*p.l ≤ 0.6
  hpos : 0 ≤ 2*p.h
  hend : 2*p.h ≤ 0.6
  heightLo : ePoly (2*p.l) + 0.00000000001 ≤
    1/((1-p.t/(2*3.1415926536))^2+(w.eh/(2*3.1415926535))^2)
  heightHi : 1/((1-p.T/(2*3.1415926535))^2+(v.el/(2*3.1415926536))^2) ≤
    ePoly (2*p.h) - 0.00000000001
  jpos : 0 ≤ p.j
  jend : p.j ≤ 0.6
  jump : 1 / (w.x/2 * (1+w.cl) / w.sh) ≤ ePoly p.j - 0.00000000001
  envelope₁ : p.T^2 ≤ 2
  envelope₂ : 1/108-0.136/3+0.136*(p.T^2+p.T^2)/36 ≤ 0
  envelope₃ : 0 ≤ 0.136-1/12+p.T^2*(1/108-0.136/3)+0.136*(p.T^2)^2/36
  slope : p.T^2 * (1+0.136*p.T^2)/3 * (1/(6*1.732)) ≤ p.dj

namespace InputOK
variable {p : Row} {v w : Node} {L : ℝ}

private theorem node_gmin (hw : w.OK) :
    w.x/2 * (1+w.cl) / w.sh ≤ (w.x/2)/tan (w.x/2) := by
  have hh : 0 < w.x/2 := half_pos hw.pos
  have hx := (half_lt_self hw.pos).trans_le hw.half
  have hc := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos],hx⟩
  have hs := sin_pos_of_pos_of_lt_pi hh (hx.trans (half_lt_self pi_pos))
  have he : (w.x/2)/tan (w.x/2) = w.x/2 * (1+cos w.x) / sin w.x := by
    rw [tan_eq_sin_div_cos,show sin w.x = 2*sin (w.x/2)*cos (w.x/2) by
      rw [← sin_two_mul,mul_div_cancel₀ _ two_ne_zero],
      show cos w.x = 2*cos (w.x/2)^2-1 by rw [← cos_two_mul,mul_div_cancel₀ _ two_ne_zero]]
    field_simp
    ring
  rw [he]
  exact (((Box.point hh).mul (Box.one.add hw.trig.cosine)).div hw.trig.sine).lo

variable (d : InputOK p v w) (a : v.OK) (b : w.OK) (h : Certificate L)
  (ht : θ L ∈ Icc p.t p.T)
include d a b h ht

theorem coordinates : m L ∈ Icc p.ml p.mh ∧ Y L ∈ Icc p.yl p.yh := by
  have hlo := d.left.ge.trans ht.1
  have hhi := ht.2.trans_eq d.right
  rw [h.root.m_exp,h.root.Y_exp]
  exact ⟨⟨d.ml.trans ((b.radial.mul b.trig.cosine).lo.trans
      (m_anti h.theta_mem.1 hhi b.half)),
    (m_anti a.pos hlo h.theta_mem.2.le).trans ((a.radial.mul a.trig.cosine).hi.trans d.mh)⟩,
   ⟨d.yl.trans ((b.radial.mul b.trig.sine).lo.trans
      (Y_anti (a.xlo.trans hlo) hhi b.half)),
    (Y_anti a.xlo hlo h.theta_mem.2.le).trans ((a.radial.mul a.trig.sine).hi.trans d.yh)⟩⟩

theorem inputs : Inputs L p.l p.h p.ang p.j p.dj := by
  have hlo := d.left.ge.trans ht.1
  have hhi := ht.2.trans_eq d.right
  have ht' : Box (θ L) p.t p.T := ⟨a.pos.trans_eq d.left.symm,ht.1,ht.2⟩
  have he : Box (ℓ L) v.el w.eh :=
    ⟨a.epos,a.logratio.lo.trans (ell_mono a.pos hlo h.theta_mem.2.le),
      (ell_mono h.theta_mem.1 hhi b.half).trans b.logratio.hi⟩
  have hn : 0 < 1 - p.T/(2*3.1415926535) := by
    rw [sub_pos,div_lt_iff₀ (by norm_num)]
    linarith only [d.right,b.xhi]
  have hr := Box.one.sub (ht'.div (Box.two.mul Box.pi)) hn
  rw [← beta_re] at hr
  have hi := he.div (Box.two.mul Box.pi)
  rw [← beta_im] at hi
  have hb := hr.sq.add hi.sq
  rw [sq,sq (β L).im,← Complex.normSq_apply] at hb
  refine ⟨h, TetrationEnergy.Single.Fixed.h_bounds h hb
    (exp_upper d.lpos d.lend d.heightLo) (exp_lower d.hpos d.hend d.heightHi),?_,?_,?_⟩
  · exact (TetrationEnergy.Single.Fixed.angle_upper hr.positive hi.positive).trans
      ((hi.div hr).hi.trans d.angle)
  · have hp := (((Box.point (half_pos b.pos)).mul (Box.one.add b.trig.cosine)).div
      b.trig.sine).pos
    exact TetrationEnergy.Single.Fixed.jump_upper h hp
      ((node_gmin b).trans (gmin_anti h.theta_mem.1 hhi b.half))
      (exp_lower d.jpos d.jend d.jump)
  · have hc : Envelope L (p.T^2) 0.136 :=
      ⟨by norm_num,ht'.sq.hi,d.envelope₁,d.envelope₂,d.envelope₃⟩
    exact fun x => (hc.uniform h x).trans d.slope

end InputOK
end TetrationEnergy.Single.RangeProof

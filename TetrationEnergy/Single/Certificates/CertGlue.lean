import TetrationEnergy.Single.Certificates.CertPolynomial

/-! Stable formulas on the real seam. Dividing by sinc instead of sin
keeps all reciprocal denominators away from zero, even at the far end. -/

set_option autoImplicit false
namespace TetrationEnergy.Single.Fixed.Cert
open Real
open Complex (I)

open Set

structure Glue where
  arg : RBox
  speed : RBox
  jump : RBox
  slope : RBox

def glue (m : Params) (t : RBox) : Glue :=
  let p := ((RBox.exactInt 1).add t.neg.exp16).recip
  let q := (RBox.exactInt 1).sub p
  let a := m.theta.mul p
  let b := m.theta.mul q
  let f := a.sincS.logS
  let h := b.sincS.logS
  let j := (f.add h).add m.ell
  let A := (a.cosS.mul a.sincS.recip).sub (.exactInt 1)
  let B := (b.cosS.mul b.sincS.recip).sub (.exactInt 1)
  ⟨(t.add f).sub h,j.neg.exp16,j,(q.mul A).sub (p.mul B)⟩

theorem one_ok : (RBox.exactInt 1).Holds 1 := by simpa using RBox.exactInt_ok 1

theorem two_ok : (RBox.exactInt 2).Holds 2 := by simpa using RBox.exactInt_ok 2

theorem sinc_range {x : ℝ} (hl : 0 < x) (hh : x ≤ 1.34) :
    0.70 ≤ sinc x ∧ sinc x ≤ 1 := by
  rw [sinc_of_ne_zero hl.ne',le_div_iff₀ hl,div_le_iff₀ hl]
  have hs := pow_le_pow_left₀ hl.le hh 2
  exact ⟨(by linarith only [hl,mul_le_mul_of_nonneg_right hs hl.le] : 0.70*x ≤ x-x^3/6).trans
    (sin_ge_sub_cube hl.le),by simpa using sin_le hl.le⟩

private theorem p_eq (x : ℝ) : p x = (1+exp (-x))⁻¹ := by
  rw [p,exp_neg]
  field_simp
  ring

private theorem slope_eq {L : ℝ} (h : Certificate L) (x : ℝ) :
    Jprime L x =
      (1-p x)*(cos (a L x)*(sinc (a L x))⁻¹-1) -
      p x*(cos (b L x)*(sinc (b L x))⁻¹-1) := by
  have ha := (h.a_mem x).1
  have hb := (h.b_mem x).1
  have hs := h.a_sin x
  have ht := h.b_sin x
  have hc : velocity L x = a L x * (1-p x) := rfl
  have hd : velocity L x = b L x * p x := by unfold velocity b; ring
  rw [Jprime,slopeF,slopeF,mul_sub,sinc_of_ne_zero ha.ne',sinc_of_ne_zero hb.ne']
  congr 1
  · rw [hc]
    field_simp
  · rw [hd]
    field_simp

variable {L : ℝ} {m : Params} {l : Pairs} {t : RBox} {x : ℝ}

theorem g_speed (h : Certificate L) (x : ℝ) : deriv (g L) x = exp (-J L x) :=
  (h.g_deriv x).deriv.trans (h.exp_neg_J x).symm

theorem glue_ok (h : Certificate L) (hm : m.Valid L l) (ht : t.Holds x)
    (hx : |x| ≤ 16) :
    (glue m t).arg.Holds (g L x) ∧ (glue m t).speed.Holds (deriv (g L) x) ∧
    (glue m t).jump.Holds (J L x) ∧ (glue m t).slope.Holds (Jprime L x) := by
  have hp := (one_ok.add (ht.neg.exp16 (by rwa [abs_neg]))).recip
    (by linarith only [exp_pos (-x)])
  rw [← p_eq] at hp
  have hq := one_ok.sub hp
  have ha : (m.theta.mul _).Holds (a L x) := hm.theta.mul hp
  have hb : (m.theta.mul _).Holds (b L x) := hm.theta.mul hq
  have ha₀ := (h.a_mem x).1
  have hb₀ := (h.b_mem x).1
  have ha₁ : a L x ≤ 1.34 := (h.a_mem x).2.le.trans (h.theta.2.le.trans (by norm_num))
  have hb₁ : b L x ≤ 1.34 := (h.b_mem x).2.le.trans (h.theta.2.le.trans (by norm_num))
  have has := ha.sincS ha₀ ha₁
  have hbs := hb.sincS hb₀ hb₁
  obtain ⟨ha₂,ha₃⟩ := sinc_range ha₀ ha₁
  obtain ⟨hb₂,hb₃⟩ := sinc_range hb₀ hb₁
  have hfa := has.logS ha₂ ha₃
  have hfb := hbs.logS hb₂ hb₃
  have hj : (glue m t).jump.Holds (J L x) := by
    rw [J,h.F_endpoint,sub_neg_eq_add]
    exact (hfa.add hfb).add hm.ell
  refine ⟨?_,?_,hj,?_⟩
  · rw [h.g_formula]
    exact (ht.add hfa).sub hfb
  · rw [g_speed h]
    apply hj.neg.exp16
    obtain ⟨h₀,h₁,h₂⟩ := h.J_bounds x
    rw [abs_neg,abs_of_pos h₀]
    linarith only [h₁,h₂]
  · rw [slope_eq h]
    have heu := ((ha.cosS ha₀ ha₁).mul (has.recip (by linarith only [ha₂]))).sub one_ok
    have hev := ((hb.cosS hb₀ hb₁).mul (hbs.recip (by linarith only [hb₂]))).sub one_ok
    exact (hq.mul heu).sub (hp.mul hev)

end TetrationEnergy.Single.Fixed.Cert


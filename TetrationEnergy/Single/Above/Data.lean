import TetrationEnergy.Single.RealFixed.Shape.LogSpeed

/-! One step transports a value, its positive derivative and the first two derivatives of the log derivative. -/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Above
open Real Set Filter Topology


/-- Data for the derivatives of a real height function along its graph. -/
structure Data where
  val : ℝ
  vel : ℝ
  slope : ℝ
  curve : ℝ

structure Regular (W : ℝ → Data) (x : ℝ) : Prop where
  pos : 0 < (W x).vel
  value : HasDerivAt (fun t => (W t).val) (W x).vel x
  speed : HasDerivAt (fun t => (W t).vel) ((W x).vel * (W x).slope) x
  slope : HasDerivAt (fun t => (W t).slope) (W x).curve x
  curve : ContinuousAt (fun t => (W t).curve) x

def push (L : ℝ) (u : Data) : Data :=
  ⟨exp (L*u.val), L*exp (L*u.val)*u.vel, u.slope+L*u.vel, u.curve+L*u.vel*u.slope⟩

def pull (L : ℝ) (u : Data) : Data :=
  let v := u.vel/(L*u.val)
  let b := u.slope-L*v
  ⟨log u.val/L, v, b, u.curve-L*v*b⟩

variable {L x : ℝ} {u : Data} {W : ℝ → Data}

theorem pull_push (h : 0 < L) (u : Data) : pull L (push L u) = u := by
  simp only [pull,push,log_exp,mul_div_cancel_left₀ _ h.ne',
    mul_div_cancel_left₀ _ (mul_pos h (exp_pos _)).ne',add_sub_cancel_right]

theorem push_pull (hl : 0 < L) (hu : 0 < u.val) : push L (pull L u) = u := by
  simp only [pull,push,mul_div_cancel₀ _ hl.ne',exp_log hu,
    mul_div_cancel₀ _ (mul_pos hl hu).ne',sub_add_cancel]

theorem Regular.shift {c : ℝ} (h : Regular W (x+c)) :
    Regular (fun t => W (t+c)) x := by
  have ht := (hasDerivAt_id' x).add_const c
  exact ⟨h.pos, by simpa only [Function.comp_def,mul_one] using h.value.comp x ht, by simpa only [Function.comp_def,mul_one] using h.speed.comp x ht,
    by simpa only [Function.comp_def,mul_one] using h.slope.comp x ht,h.curve.comp (f:=fun z => z+c) ht.continuousAt⟩

theorem Regular.next (h : Regular W x) (hl : 0 < L) :
    Regular (fun t => push L (W t)) x := by
  have hf := (h.value.const_mul L).exp
  have hv := (hf.const_mul L).mul h.speed
  have hb := h.slope.add (h.speed.const_mul L)
  refine ⟨mul_pos (mul_pos hl (exp_pos _)) h.pos,?_,?_,?_,?_⟩
  · simp only [push]
    convert hf using 1
    ring
  · simp only [push]
    convert hv using 1 <;> first | rfl | ring
  · simp only [push]
    convert hb using 1 <;> first | rfl | ring
  · exact h.curve.add ((continuousAt_const.mul h.speed.continuousAt).mul h.slope.continuousAt)

theorem Regular.prev (h : Regular W x) (hl : 0 < L) (hu : 0 < (W x).val) :
    Regular (fun t => pull L (W t)) x := by
  have hp := mul_pos hl hu
  have hv := h.speed.div (h.value.const_mul L) hp.ne'
  have hb := h.slope.sub (hv.const_mul L)
  refine ⟨div_pos h.pos hp,?_,?_,?_,?_⟩
  · simp only [pull]
    convert (h.value.log hu.ne').div_const L using 1 <;> first | rfl | field_simp
  · simp only [pull]
    convert hv using 1 <;> first | rfl | field_simp
  · simp only [pull]
    convert hb using 1 <;> first | rfl | field_simp
  · exact h.curve.sub ((continuousAt_const.mul hv.continuousAt).mul hb.continuousAt)

end TetrationEnergy.Single.Above

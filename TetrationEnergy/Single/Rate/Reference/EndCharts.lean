import TetrationEnergy.Single.Rate.Reference.EndParam

/-! Exact coordinates at the upper endpoint. -/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Rate.EndParam
open Set Filter Topology Metric Real
open Complex (I)
variable {T : ℝ} {D : ℂ} {X Y : ℂ → ℂ} (p : EndParam T D X Y)

def forward (z : ℂ) := z + p.b (Complex.exp z)
def back (s : ℂ) := s + p.c (Complex.exp s)
def P (t : ℂ) := Maps.frac T (t * Complex.exp (p.c t))
def Q (w : ℂ) := Maps.frac T w * Complex.exp (p.b (Maps.frac T w))
def chart (s : ℂ) := p.P (Complex.exp s)

theorem chart_eq (s : ℂ) : p.chart s = Strip.chi T (p.back s) := by
  unfold chart back P
  rw [show Strip.chi T (s+p.c (Complex.exp s)) =
    Maps.frac T (Complex.exp (s+p.c (Complex.exp s))) from rfl,Complex.exp_add]

theorem exp_forward (z : ℂ) :
    Complex.exp (p.forward z) = Complex.exp z * Complex.exp (p.b (Complex.exp z)) :=
  Complex.exp_add _ _

theorem forward_back : ∀ᶠ z in leftward, p.forward (p.back z) = z := by
  filter_upwards [exp_leftward.eventually p.inv] with z hz
  rw [forward,back,Complex.exp_add,add_assoc,hz,add_zero]

theorem back_forward : ∀ᶠ z in leftward, p.back (p.forward z) = z := by
  filter_upwards [exp_leftward.eventually p.rev] with z hz
  rw [back,forward,Complex.exp_add,add_assoc,hz,add_zero]

theorem chart_forward : ∀ᶠ z in leftward, p.chart (p.forward z) = Strip.chi T z := by
  filter_upwards [p.back_forward] with z hz
  rw [chart_eq,hz]

theorem P_zero : p.P 0 = Maps.a T := by
  rw [P,zero_mul]
  exact Corner.parameter_zero _

theorem P_an : AnalyticAt ℂ p.P 0 :=
  (show AnalyticAt ℂ (Maps.frac T) ((0:ℂ)*Complex.exp (p.c 0)) from
    Maps.frac_analytic (by rw [zero_mul]; exact (Maps.b_ne T).symm)).comp (f := fun t => t * Complex.exp (p.c t))
      (analyticAt_id.mul p.c_an.cexp)

theorem Q_zero : p.Q (Maps.a T) = 0 := by simp [Q, Maps.frac,Corner.parameter]

theorem Q_an : AnalyticAt ℂ p.Q (Maps.a T) := by
  have hf := Maps.frac_analytic (Maps.a_ne_b p.angle)
  exact hf.mul ((show AnalyticAt ℂ p.b (Maps.frac T (Maps.a T)) by
    simpa [Maps.frac,Corner.parameter] using p.b_an).comp hf).cexp

theorem QP : (p.Q ∘ p.P) =ᶠ[𝓝 0] id := by
  have ht : Tendsto (fun t : ℂ => t * Complex.exp (p.c t)) (𝓝 0) (𝓝 0) := by
    simpa using! (continuousAt_id.mul p.c_an.cexp.continuousAt).tendsto
  filter_upwards [p.inv,ht.eventually (eventually_ne_nhds (Maps.b_ne T).symm)] with t hi ht'
  rw [Function.comp_apply,Q,P,Maps.frac_involutive p.angle ht',mul_assoc,← Complex.exp_add,hi,
    Complex.exp_zero,mul_one,id]

theorem P_ne : deriv p.P 0 ≠ 0 := by
  have hq : AnalyticAt ℂ p.Q (p.P 0) := p.P_zero.symm ▸ p.Q_an
  have h := (hq.differentiableAt.hasDerivAt.comp 0 p.P_an.differentiableAt.hasDerivAt).deriv
  rw [p.QP.deriv_eq,deriv_id] at h
  exact right_ne_zero_of_mul (h.symm.trans_ne one_ne_zero)

theorem Q_chi : ∀ᶠ z in leftward, p.Q (Strip.chi T z) = Complex.exp (p.forward z) := by
  filter_upwards [exp_leftward.eventually (eventually_ne_nhds (Maps.b_ne T).symm)] with z hz
  rw [Q,show Strip.chi T z = Maps.frac T (Complex.exp z) from rfl,
    Maps.frac_involutive p.angle hz,exp_forward]

theorem forward_small : Tendsto (fun z => p.b (Complex.exp z)) leftward (𝓝 0) := by
  simpa only [p.b_zero] using! p.b_an.continuousAt.tendsto.comp exp_leftward

theorem back_small : Tendsto (fun z => p.c (Complex.exp z)) leftward (𝓝 0) := by
  simpa only [p.c_zero] using! p.c_an.continuousAt.tendsto.comp exp_leftward

end TetrationEnergy.Single.Rate.EndParam

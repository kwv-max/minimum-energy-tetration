import TetrationEnergy.Single.RealFixed.Shape.Cells

/-! Logarithmic slope bounds for every real height solution on its differentiability domain. -/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.RealFixed
open Real Set Filter Topology Welding Recover


variable {L x y a : ℝ} {T : ℝ → ℝ} (p : Param L)

def logSpeed (T : ℝ → ℝ) (x : ℝ) := log (deriv T x)

/-- Only a tail of the solution needs a strictly positive derivative. -/
def TailConvex (T : ℝ → ℝ) : Prop :=
  ∃ a : ℝ, (∀ x > a, DifferentiableAt ℝ T x ∧ 0 < deriv T x) ∧
    ConvexOn ℝ (Ioi a) (logSpeed T)

theorem deriv_step (ht : HeightSolution L T) (hx : -2 < x)
    (hd : DifferentiableAt ℝ T x) (hd' : DifferentiableAt ℝ T (x+1)) :
    deriv T (x+1) = L*T (x+1)*deriv T x := by
  have hu := hd'.hasDerivAt.comp x ((hasDerivAt_id' x).add_const 1)
  have hv := (hd.hasDerivAt.const_mul L).exp
  have hh : (fun t => exp (L*T t)) =ᶠ[𝓝 x] T ∘ (fun t : ℝ => t+1) :=
    (lt_mem_nhds hx).mono fun t h => (ht.step t h).symm
  have he := (hu.congr_of_eventuallyEq hh).unique hv
  rw [ht.step _ hx]
  simpa only [mul_one,mul_comm L,mul_assoc] using he

theorem logSpeed_step (hL : 0 < L) (ht : HeightSolution L T) (hx : -2 < x)
    (hd : DifferentiableAt ℝ T x) (hd' : DifferentiableAt ℝ T (x+1))
    (hp : 0 < deriv T x) :
    logSpeed T (x+1) = log L + L*T x + logSpeed T x := by
  have hu : 0 < T (x+1) := by rw [ht.step _ hx]; exact exp_pos _
  rw [logSpeed,deriv_step ht hx hd hd',log_mul (mul_pos hL hu).ne' hp.ne',
    log_mul hL.ne' hu.ne',ht.step _ hx,log_exp,logSpeed]

theorem Param.logSpeed_bound (ht : HeightSolution L T) (hx : -2 < x)
    (hv : ∀ x > a, DifferentiableAt ℝ T x ∧ 0 < deriv T x)
    (hc : ConvexOn ℝ (Ioi a) (logSpeed T)) (ha : a < x)
    (hxy : x < y) (hh : y ≤ x+1) :
    logSpeed T y - logSpeed T x ≤ log p.t * (y-x) := by
  have hb : a < x+1 := by linarith
  have hu := hc.secant_mono (show x ∈ Ioi a from ha)
    (show y ∈ Ioi a from ha.trans hxy) (show x+1 ∈ Ioi a from hb)
    hxy.ne' (by linarith) hh
  rw [show x+1-x = 1 by ring,div_one,logSpeed_step p.Lpos ht hx
    (hv x ha).1 (hv _ hb).1 (hv x ha).2,add_sub_cancel_right] at hu
  refine (div_le_iff₀ (sub_pos.mpr hxy)).mp (hu.trans ?_)
  have hs := mul_le_mul_of_nonneg_left (p.below ht hx).le p.Lpos.le
  have he : log p.t = log L + p.t := by
    calc
      log p.t = log (L * exp p.t) := by rw [p.fixed]
      _ = _ := by rw [log_mul p.Lpos.ne' (exp_pos _).ne',log_exp]
  rw [he]
  exact add_le_add le_rfl (hs.trans_eq p.fixed)

end TetrationEnergy.Single.RealFixed

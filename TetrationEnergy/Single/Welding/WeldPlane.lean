import TetrationEnergy.Single.Welding.WeldGraph

/-! The continuous logarithmic field on the graph strip is holomorphic
in its interior. It is defined by ordinary absolutely convergent integrals. -/
noncomputable section
namespace TetrationEnergy.Single.Weld
open Set Metric Complex MeasureTheory Filter Topology Fixed
open scoped Real ComplexConjugate

variable {L e h0 x y : ℝ} {u : Cb} {b : Box} {z : ℂ}

def planeH (L h0 e : ℝ) (u : Cb) (z : ℂ) := H L h0 e u (foot u z) (depth u z)

theorem planeH_at (hu : mapsBox b u) (L h0 e x y : ℝ) :
    planeH L h0 e u (atFiber u x y) = H L h0 e u x y := by
  rw [planeH,foot_atFiber hu,depth_atFiber hu]

theorem planeH_cont (h : Certificate L) (hu : mapsBox b u) (h0 e : ℝ) :
    Continuous (planeH L h0 e u) :=
  (H_cont h hu h0 e).comp ((foot_cont hu).prodMk (depth_cont hu))

theorem planeH_local (h : Certificate L) (hu : mapsBox b u) (he : |e| = 1)
    (hz : z ∈ domain u e) :
    planeH L h0 e u =ᶠ[𝓝 z] localH L h0 e u (foot u z) := by
  have hn : between e (path u (foot u z)-z) := hz
  obtain ⟨_,_,r,hr,hh⟩ := kernel_near he hn
  have ht := (foot_cont hu).continuousAt (x := z) (ball_mem_nhds _ hr)
  filter_upwards [ht,hh] with w hw hh'
  have hm : Integrable (anchored L u (foot u w) w) := by
    simpa only [recover hu] using anchored_int h hu (foot u w) (depth u w)
  have ha := localH_eq (h0 := h0) h hu he (foot u w) (depth u w)
  rw [recover hu] at ha
  rw [planeH,← ha]
  have hc : OrdConnected (ball (foot u z) r) := (convex_ball _ _).ordConnected
  have hp := mem_ball_self (x := foot u z) hr
  rcases le_total (foot u w) (foot u z) with hl|hl
  · exact anchor_move h he hl (fun t ht => (hh' t (hc.out hw hp ht)).1) (Or.inl hm)
  · exact (anchor_move h he hl (fun t ht => (hh' t (hc.out hp hw ht)).1) (Or.inr hm)).symm

theorem planeH_diff (h : Certificate L) (hu : mapsBox b u) (he : |e| = 1)
    (hz : z ∈ domain u e) : DifferentiableAt ℂ (planeH L h0 e u) z := by
  have hh := localH_diff h hu he (y := depth u z) hz h0 (foot u z)
  rw [recover hu] at hh
  exact hh.congr_of_eventuallyEq (planeH_local h hu he hz)

theorem planeH_bounds (h : Certificate L) (hu : mapsBox b u) (he : |e| = 1)
    (hb : Bounds b h0) (hz : e * depth u z ∈ Icc 0 (2*π)) :
    (planeH L h0 e u z).re ∈ Icc b.lo (b.hi+0.17) ∧
    |(planeH L h0 e u z).im| ≤ b.width := by
  refine ⟨?_,(H_im h hu he _ _).trans hb.sides⟩
  unfold planeH
  obtain ⟨hl,hr⟩ := abs_le.mp (H_re (h0 := h0) h hu he (foot u z) (depth u z))
  obtain ⟨hj,hx,hy⟩ := h.J_bounds (foot u z)
  have hs := div_nonneg hz.1 (by positivity : 0 ≤ 2*π)
  have ht := (div_le_one (by positivity : 0 < 2*π)).mpr hz.2
  unfold center at hl hr
  constructor
  · linarith only [hl,hb.lower,hx,hy,mul_nonneg hs hj.le]
  · linarith only [hr,hb.upper,hx,hy,mul_le_mul_of_nonneg_right ht hj.le]

def vector (L h0 e : ℝ) (u : Cb) (z : ℂ) := exp (-planeH L h0 e u z)

theorem vector_cont (h : Certificate L) (hu : mapsBox b u) (h0 e : ℝ) :
    Continuous (vector L h0 e u) := (planeH_cont h hu h0 e).neg.cexp

theorem vector_diff (h : Certificate L) (hu : mapsBox b u) (he : |e| = 1)
    (hz : z ∈ domain u e) : DifferentiableAt ℂ (vector L h0 e u) z :=
  (planeH_diff h hu he hz).neg.cexp

theorem Solves.vector_start (hu : Solves b L h0 e u) (x : ℝ) :
    vector L h0 e u (path u x) = exp (-u x) := by
  have hh := planeH_at hu.1 L h0 e x 0
  rw [← step,hu.2,atFiber,ofReal_zero,zero_mul,sub_zero] at hh
  rw [vector,hh]

theorem Solves.vector_end (h : Certificate L) (he : |e| = 1)
    (hu : Solves b L h0 e u) (x : ℝ) :
    vector L h0 e u (atFiber u x (e*(2*π))) * exp (u x) = ((deriv (g L) x:ℝ):ℂ) := by
  rw [vector,planeH_at hu.1,mul_comm e,H_jump _ _ he,← step,hu.2,← exp_add,
      show -(u x + (J L x : ℂ)) + u x = -(J L x:ℂ) by ring,
      ← ofReal_neg,← ofReal_exp,h.exp_neg_J,(h.g_deriv x).deriv]

end TetrationEnergy.Single.Weld

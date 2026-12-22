import TetrationEnergy.Single.Welding.WeldEnds
import TetrationEnergy.Single.Welding.WeldConstants
import TetrationEnergy.Single.Warp.WarpPrimitiveValue

/-! The boundary displacement is determined by the two ends. -/
noncomputable section
namespace TetrationEnergy.Single.Weld
open Set Complex Filter Topology Fixed MeasureTheory
open scoped Real ComplexConjugate

variable {L h0 e : ℝ} {b : Box} {u : Cb}

def sigma (L h0 e : ℝ) (u : Cb) := primitive u e (vector L h0 e u)

def lengthIntegral (L h0 e : ℝ) (u : Cb) (x : ℝ) :=
  ∫ t in (0:ℝ)..2*π, vector L h0 e u (atFiber u x (e*t))

def endpoint (L h0 e : ℝ) (u : Cb) :=
  -I * (e:ℂ) * lengthIntegral L h0 e u 0

theorem length_limit (h : Certificate L) (he : |e| = 1) (hb : Bounds b h0)
    (hu : mapsBox b u) :
    Tendsto (lengthIntegral L h0 e u) atBot (𝓝 ((2*π:ℂ) * limitVector L h0 e u)) := by
  have hh := intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (a := 0) (b := 2*π) (l := atBot) (μ := volume)
    (F := fun (x t : ℝ) => vector L h0 e u (atFiber u x (e*t)))
    (f := fun _ => limitVector L h0 e u)
    (fun _ => Real.exp (-b.lo)) (Eventually.of_forall fun x => by
      have hc := vector_cont h hu h0 e
      have hm : Continuous (fun t : ℝ => vector L h0 e u (atFiber u x (e*t))) := by
        unfold atFiber; fun_prop
      exact hm.aestronglyMeasurable) (Eventually.of_forall fun x => ae_of_all _ fun t ht => by
        rw [uIoc_of_le (by positivity : 0 ≤ 2*π)] at ht
        have hk : e * depth u (atFiber u x (e*t)) ∈ Icc 0 (2*π) := by
          rw [depth_atFiber hu,flip_y he]
          exact Ioc_subset_Icc_self ht
        rw [vector,norm_exp,neg_re]
        exact Real.exp_le_exp.mpr (neg_le_neg (planeH_bounds h hu he hb hk).1.1))
    intervalIntegrable_const (ae_of_all _ fun t ht => by
      rw [uIoc_of_le (by positivity : 0 ≤ 2*π)] at ht
      exact vector_left (h0 := h0) (e := e) h hu tendsto_id (y := fun _ => e*t)
        (Eventually.of_forall fun _ => by rw [flip_y he]; exact Ioc_subset_Icc_self ht))
  unfold lengthIntegral
  simpa only [intervalIntegral.integral_const,sub_zero,real_smul,ofReal_mul,ofReal_ofNat] using hh

theorem Solves.endpoint_real (h : Certificate L) (he : |e| = 1) (hb : Bounds b h0)
    (hu : Solves b L h0 e u) : (endpoint L h0 e u).re = 0 := by
  have ha (t : ℝ) : conj (vector L h0 e u (atFiber u 0 (e*t))) =
      vector L h0 e u (atFiber u 0 (e*t)) := by
    rw [vector,planeH_at hu.1,← exp_conj,map_neg,← hu.H_reflect h he hb,neg_zero]
  have hm : conj (lengthIntegral L h0 e u 0) = lengthIntegral L h0 e u 0 := by
    unfold lengthIntegral intervalIntegral
    rw [map_sub,← integral_conj,← integral_conj]
    simp only [ha]
  have hh := congrArg Complex.im hm
  rw [conj_im] at hh
  have hh' : (lengthIntegral L h0 e u 0).im = 0 := by linarith
  simp [endpoint,hh']

theorem Solves.head (hu : Solves b L h0 e u) (z₀ : ℂ) (x : ℝ) :
    sigma L h0 e u z₀ (path u x) = (x:ℂ)+z₀ :=
  primitive_head hu.1 _ _ _ _

theorem Solves.tail (h : Certificate L) (he : |e| = 1)
    (hu : Solves b L h0 e u) (z₀ : ℂ) (x : ℝ) :
    sigma L h0 e u z₀ (atFiber u x (e*(2*π))) = (g L x:ℂ)+z₀+endpoint L h0 e u := by
  have hg : g L 0 = 0 := by
    have h' := g_odd L 0
    rw [neg_zero] at h'
    linarith
  rw [sigma,primitive_tail_real hu.1 he (vector_cont h hu.1 h0 e)
    (fun _ hz => (vector_diff h hu.1 he hz).differentiableWithinAt)
    hu.vector_start (fun t => (h.g_deriv t).differentiableAt) hg (hu.vector_end h he),
    primitive_atFiber hu.1 he,ofReal_zero]
  unfold endpoint lengthIntegral
  ring

theorem Solves.period_eq (h : Certificate L) (he : |e| = 1) (hb : Bounds b h0)
    (hu : Solves b L h0 e u) :
    (ℓ L:ℂ) + endpoint L h0 e u = -I * (e:ℂ) * ((2*π:ℂ) * limitVector L h0 e u) := by
  have hh := ((continuous_ofReal.tendsto _).comp (g_left h)).add_const (endpoint L h0 e u)
  apply tendsto_nhds_unique hh
  apply ((length_limit h he hb hu.1).const_mul (-I * (e:ℂ))).congr'
  filter_upwards with x
  have hx := hu.tail h he 0 x
  rw [sigma,primitive_atFiber hu.1 he] at hx
  simp only [Function.comp_apply,ofReal_sub,lengthIntegral]
  linear_combination hx

end TetrationEnergy.Single.Weld

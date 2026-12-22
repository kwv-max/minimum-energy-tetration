import TetrationEnergy.Single.Welding.WeldSlopes
import TetrationEnergy.Single.Warp.WarpPrimitive
import TetrationEnergy.Single.Warp.Warp

/-! Two straight strips and their inverse coordinates. -/
noncomputable section
namespace TetrationEnergy.Single.Weld
open Set Complex Filter Topology Fixed Warp
open scoped Real ComplexConjugate

variable {L h0 e : ℝ} {b : Box} {u : Cb} {z : ℂ}

theorem Solves.path_reflect (h : Certificate L) (he : |e| = 1) (hb : Bounds b h0)
    (hu : Solves b L h0 e u) (x : ℝ) : path u (-x) = -conj (path u x) := by
  have hm : mirror u = u := BoundedContinuousFunction.ext fun t => by
    rw [mirror_apply,hu.symmetric h he hb,conj_conj]
  have hh := path_mirror u (-x)
  rwa [hm,neg_neg] at hh

theorem Solves.plane_reflect (h : Certificate L) (he : |e| = 1) (hb : Bounds b h0)
    (hu : Solves b L h0 e u) (z : ℂ) :
    planeH L h0 e u (-conj z) = conj (planeH L h0 e u z) := by
  have ha (x y : ℝ) : -conj (atFiber u x y) = atFiber u (-x) y := by
    rw [atFiber,atFiber,hu.path_reflect h he hb,map_sub,map_mul,conj_ofReal,conj_I]
    ring
  rw [← recover hu.1 z,ha,planeH_at hu.1,planeH_at hu.1,hu.H_reflect h he hb]

theorem Solves.sigma_cont (h : Certificate L) (hu : Solves b L h0 e u) (z₀ : ℂ) :
    Continuous (sigma L h0 e u z₀) :=
  primitive_continuous hu.1 _ (vector_cont h hu.1 h0 e) _

theorem Solves.sigma_deriv (h : Certificate L) (he : |e| = 1) (hu : Solves b L h0 e u)
    (z₀ : ℂ) (hz : z ∈ domain u e) :
    HasDerivAt (sigma L h0 e u z₀) (vector L h0 e u z) z :=
  primitive_deriv hu.1 he (vector_cont h hu.1 h0 e)
    (fun _ hw => (vector_diff h hu.1 he hw).differentiableWithinAt) hu.vector_start z₀ hz

def baseGraph (u : Cb) (x : ℝ) := (path u (Warp.parameter (path u) x)).im

theorem baseGraph_cont (hu : mapsBox b u) : Continuous (baseGraph u) :=
  continuous_im.comp ((path_cont u).comp (path_seam hu).parameter_continuous)

theorem baseGraph_at (hu : mapsBox b u) (s : ℝ) :
    baseGraph u (path u s).re = (path u s).im := by
  rw [baseGraph,(path_seam hu).parameter_left]

theorem outer_domain (u : Cb) :
    band (bottom (path u)) (upper (bottom (path u))) = domain u 1 := by
  ext z
  simp only [band,bottom,upper,mem_setOf_eq,mem_Ioo,domain,depth,foot,one_mul]
  constructor <;> rintro ⟨ha,hb⟩ <;> constructor <;> linarith

theorem inner_domain (u : Cb) :
    band (baseGraph u) (upper (baseGraph u)) = domain u (-1) := by
  ext z
  simp only [band,baseGraph,upper,mem_setOf_eq,mem_Ioo,domain,depth,foot,neg_one_mul]
  constructor <;> rintro ⟨ha,hb⟩ <;> constructor <;> linarith

def outerSigma (L : ℝ) (u : Cb) := sigma L (h₀ L) 1 u (point 0 (2*π))
def innerSigma (L : ℝ) (u : Cb) := sigma L (innerHeight L) (-1) u 0

theorem outer_head (hu : Solves outer L (h₀ L) 1 u) (s : ℝ) :
    outerSigma L u (path u s) = point s (2*π) := by
  simp [outerSigma,hu.head,point]

theorem outer_tail (h : Certificate L) (hu : Solves outer L (h₀ L) 1 u) (s : ℝ) :
    outerSigma L u (path u s-2*(π:ℂ)*I) = point (g L s) (θ L) := by
  have hh := hu.tail h abs_one (point 0 (2*π)) s
  rw [atFiber,one_mul,ofReal_mul,ofReal_ofNat,(outer_slopes h hu).2] at hh
  rw [outerSigma,hh]
  simp only [point,ofReal_zero,ofReal_sub,ofReal_mul,ofReal_ofNat]
  ring

theorem inner_head (h : Certificate L) (hu : Solves (inner h) L (innerHeight L) (-1) u)
    (s : ℝ) : innerSigma L u (path u s) = point s 0 := by
  simp [innerSigma,hu.head,point]

theorem inner_tail (h : Certificate L) (hu : Solves (inner h) L (innerHeight L) (-1) u)
    (s : ℝ) : innerSigma L u (path u s + 2*(π:ℂ)*I) = point (g L s) (θ L) := by
  have hh := hu.tail h (by norm_num) 0 s
  rw [atFiber,neg_one_mul,ofReal_neg,ofReal_mul,ofReal_ofNat,neg_mul,sub_neg_eq_add,
    (inner_slopes h hu).2,add_zero] at hh
  exact hh

theorem Solves.sigma_reflect (h : Certificate L) (he : |e| = 1) (hb : Bounds b h0)
    (hu : Solves b L h0 e u) {z₀ : ℂ} (hz : z₀.re = 0) (z : ℂ) :
    sigma L h0 e u z₀ (-conj z) = -conj (sigma L h0 e u z₀ z) := by
  have ha (x y : ℝ) : -conj (atFiber u x y) = atFiber u (-x) y := by
    rw [atFiber,atFiber,hu.path_reflect h he hb,map_sub,map_mul,conj_ofReal,conj_I]
    ring
  have hf (x y : ℝ) : vector L h0 e u (atFiber u (-x) y) =
      conj (vector L h0 e u (atFiber u x y)) := by
    rw [← ha,vector,hu.plane_reflect h he hb,vector,← exp_conj,map_neg]
  rw [← recover hu.1 z,ha]
  have hh := primitive_reflect_atFiber hu.1 he hf hz (foot u z) (e * depth u z)
  rw [flip_y he] at hh
  exact hh

def tau (u : Cb) (c : ℝ) := move c (bottom (path u))
def Φ (L : ℝ) (u : Cb) (c : ℝ) := translate c (outerSigma L u)
def χ (L : ℝ) (u : Cb) (c : ℝ) := chi (Φ L u c) (tau u c) (upper (tau u c))
def ψ (L : ℝ) (u : Cb) := chi (innerSigma L u) (baseGraph u) (upper (baseGraph u))

structure Outside (L : ℝ) (u : Cb) (c : ℝ) : Prop where
  solved : Solves outer L (h₀ L) 1 u
  vert : Vertical (tau u c) (upper (tau u c)) (Real.exp (-0.47)*Real.cos 0.132) (Φ L u c)
  edges : FlatBoundary (Φ L u c) (tau u c) (upper (tau u c)) (θ L) (2*π)
  inverse_deriv : ∀ w ∈ flat (θ L) (2*π), deriv (χ L u c) w =
    exp (translate c (planeH L (h₀ L) 1 u) (χ L u c w))
  reflect : ∀ w ∈ closedFlat (θ L) (2*π), χ L u c (-conj w) = -conj (χ L u c w)
  normalize : χ L u c (point 0 π) = point 0 π
  seam : ∀ r, χ L u c (point r (2*π)) = χ L u c (point (g L r) (θ L)) + 2*(π:ℂ)*I
  path_eq : ∀ r, χ L u c (point r (2*π)) = path u r + (c:ℂ)*I

theorem outside_exists (h : Certificate L) : ∃ u c, Outside L u c := by
  obtain ⟨u,hu,_⟩ := outer_solution h
  have hp := path_seam hu.1
  have hd : ∀ z ∈ band (bottom (path u)) (upper (bottom (path u))),
      HasDerivAt (outerSigma L u) (vector L (h₀ L) 1 u z) z := by
    rw [outer_domain]
    exact fun _ hz => hu.sigma_deriv h abs_one _ hz
  have hm : ∀ z ∈ band (bottom (path u)) (upper (bottom (path u))),
      (planeH L (h₀ L) 1 u z).re ∈ Icc 0 0.47 ∧ |(planeH L (h₀ L) 1 u z).im| ≤ 0.132 := by
    rw [outer_domain]
    intro z hz
    have hh := planeH_bounds h hu.1 abs_one (outer_bounds h)
      (z := z) (Ioo_subset_Icc_self hz)
    norm_num [outer] at hh ⊢
    exact hh
  obtain ⟨c,hv,hf,_,_,_,_,hD,hr,hn,hs,hp'⟩ := hp.coordinates
    (hu.path_reflect h abs_one (outer_bounds h))
    (show θ L ≤ π by linarith [h.theta_mem.2,Real.pi_pos])
    (hu.sigma_cont h (point 0 (2*π))).continuousOn hd
    ⟨by norm_num,by linarith [Real.pi_gt_three]⟩ hm
    (fun z _ => hu.plane_reflect h abs_one (outer_bounds h) z) (outer_head hu) (outer_tail h hu)
  exact ⟨u,c,hu,hv,hf,hD,hr,hn,hs,hp'⟩

theorem baseGraph_point (hu : mapsBox b u) (x : ℝ) :
    point x (baseGraph u x) = path u (Warp.parameter (path u) x) := by
  apply Complex.ext
  · rw [point_re,(path_seam hu).parameter_spec]
  · rw [point_im]; rfl

theorem upper_point (hu : mapsBox b u) (x : ℝ) :
    point x (upper (baseGraph u) x) = path u (Warp.parameter (path u) x) + 2*(π:ℂ)*I := by
  rw [← baseGraph_point hu]
  simp only [point,upper,ofReal_add,ofReal_mul,ofReal_ofNat]
  ring

theorem inner_flat (h : Certificate L) (hu : Solves (inner h) L (innerHeight L) (-1) u) :
    FlatBoundary (innerSigma L u) (baseGraph u) (upper (baseGraph u)) 0 (θ L) := by
  intro x
  unfold Warp.vertical
  rw [baseGraph_point hu.1,upper_point hu.1,inner_head h hu,inner_tail h hu,point_im,point_im]
  exact ⟨rfl,rfl⟩

def innerRate (L : ℝ) := Real.exp (-(innerHeight L + 0.24 + 0.17))*Real.cos 0.47

structure Inside (h : Certificate L) (u : Cb) : Prop where
  solved : Solves (inner h) L (innerHeight L) (-1) u
  vert : Vertical (baseGraph u) (upper (baseGraph u)) (innerRate L) (innerSigma L u)
  edges : FlatBoundary (innerSigma L u) (baseGraph u) (upper (baseGraph u)) 0 (θ L)
  inverse_deriv : ∀ w ∈ flat 0 (θ L), deriv (ψ L u) w =
    exp (planeH L (innerHeight L) (-1) u (ψ L u w))
  reflect : ∀ w ∈ closedFlat 0 (θ L), ψ L u (-conj w) = -conj (ψ L u w)
  seam : ∀ r, ψ L u (point (g L r) (θ L)) = ψ L u (point r 0) + 2*(π:ℂ)*I
  path_eq : ∀ r, ψ L u (point r 0) = path u r

theorem inside_exists (h : Certificate L) : ∃ u, Inside h u := by
  obtain ⟨u,hu,_⟩ := inner_solution h
  have hp := path_seam hu.1
  have he : |(-1:ℝ)| = 1 := by norm_num
  have hd : ∀ z ∈ band (baseGraph u) (upper (baseGraph u)),
      HasDerivAt (innerSigma L u) (exp (-planeH L (innerHeight L) (-1) u z)) z := by
    rw [inner_domain]
    exact fun _ hz => hu.sigma_deriv h he _ hz
  have hlow : 0 ≤ (inner h).lo := by
    change 0 ≤ innerHeight L - 0.33
    rw [sub_nonneg,← Real.exp_le_exp]
    exact (exp_upper (b := 1.4) (by norm_num) (by norm_num) (by norm_num [ePoly])).trans
      ((show (1.4:ℝ) ≤ 4.55 by norm_num).trans (inner_height_bounds h).1)
  have hm : ∀ z ∈ band (baseGraph u) (upper (baseGraph u)),
      (planeH L (innerHeight L) (-1) u z).re ∈ Icc 0 (innerHeight L + 0.24 + 0.17) ∧
      |(planeH L (innerHeight L) (-1) u z).im| ≤ 0.47 := by
    rw [inner_domain]
    intro z hz
    have hh := planeH_bounds h hu.1 he (inner_bounds h) (z := z) (Ioo_subset_Icc_self hz)
    exact ⟨⟨hlow.trans hh.1.1,hh.1.2⟩,hh.2⟩
  have hv := (vertical_exp (t := upper (baseGraph u)) (baseGraph_cont hu.1)
    ((baseGraph_cont hu.1).add continuous_const)
    (fun _ => lt_add_of_pos_right _ (by positivity : (0:ℝ) < 2*π))
    (hu.sigma_cont h 0).continuousOn hd
    (show (0.47:ℝ) ∈ Ico 0 (π/2) from ⟨by norm_num,by linarith [Real.pi_gt_three]⟩) hm).1
  have hf := inner_flat h hu
  have hr : ∀ x, baseGraph u (-x) = baseGraph u x := by
    intro x
    have hh := hp.bottom_even (hu.path_reflect h he (inner_bounds h)) x
    exact sub_left_inj.mp hh
  have hh (r : ℝ) : ψ L u (point r 0) = path u r := by
    rw [ψ,← inner_head h hu]
    apply hv.chi_closed_left hf
    change (path u r).im ∈ Icc (baseGraph u (path u r).re) (upper (baseGraph u) (path u r).re)
    rw [upper,baseGraph_at hu.1]
    exact ⟨le_rfl,le_add_of_nonneg_right (by positivity)⟩
  refine ⟨u,hu,hv,hf,fun _ hz => hv.chi_exp hf hd hz,?_,?_,hh⟩
  · exact fun _ hz => hv.chi_reflect hf hr (fun x => by simp [upper,hr])
      (fun z _ => hu.sigma_reflect h he (inner_bounds h) (by simp) z) hz
  · intro r
    rw [hh,ψ,← inner_tail h hu]
    apply hv.chi_closed_left hf
    simp only [closedBand,mem_setOf_eq]
    simp [upper,baseGraph_at hu.1,Real.pi_pos.le]

theorem both_strips (h : Certificate L) : (∃ u c, Outside L u c) ∧ (∃ u, Inside h u) :=
  ⟨outside_exists h,inside_exists h⟩

theorem two_strips : (∃ u c, Outside (Real.log 2) u c) ∧ (∃ u, Inside Fixed.two u) :=
  both_strips Fixed.two

theorem e_strips : (∃ u c, Outside 1 u c) ∧ (∃ u, Inside Fixed.e u) :=
  both_strips Fixed.e

end TetrationEnergy.Single.Weld

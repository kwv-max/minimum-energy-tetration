import TetrationEnergy.Single.Welding.WeldBranch

/-! Moving the splitting point of the logarithmic integral.
The gain at the cut is an exact real derivative. -/
noncomputable section
namespace TetrationEnergy.Single.Weld
open Set Complex MeasureTheory Filter Topology Fixed
open scoped Real

variable {L e h0 x y : ℝ} {u : Cb} {b : Box} {z : ℂ}

def atFiber (u : Cb) (x y : ℝ) := path u x - (y:ℂ) * I

def edge (L e : ℝ) (u : Cb) (z : ℂ) (t : ℝ) : ℂ :=
  (J L t:ℂ)*(path u t - z - ((e*π:ℝ):ℂ)*I)

def edgeD (L e : ℝ) (u : Cb) (z : ℂ) (t : ℝ) : ℂ :=
  (Jprime L t:ℂ)*(path u t - z - ((e*π:ℝ):ℂ)*I) + (J L t:ℂ)*exp (u t)

def anchored (L : ℝ) (u : Cb) (x : ℝ) (z : ℂ) (t : ℝ) :=
  linearTerm L u x t / 2 - (Jprime L t:ℂ)*K (flip (t-x) (path u t-z))

def localH (L h0 e : ℝ) (u : Cb) (x : ℝ) (z : ℂ) :=
  (h0:ℂ) + scale e (edge L e u z x + ∫ t, anchored L u x z t)

theorem anchored_int (h : Certificate L) (hu : mapsBox b u) (x y : ℝ) :
    Integrable (anchored L u x (atFiber u x y)) := by
  refine ((linear_int h hu x).div_const 2).sub ?_
  have hh := (log_int h hu x y).comp_add_right (-x)
  simpa only [logTerm,jump,add_neg_cancel_right,add_comm,← sub_eq_add_neg,
    add_sub_cancel,atFiber,sub_sub_eq_add_sub,add_sub_assoc] using hh

theorem anchored_integral (h : Certificate L) (hu : mapsBox b u) (x y : ℝ) :
    (∫ t, anchored L u x (atFiber u x y) t) = lin L u x / 2 - logPart L u x y := by
  rw [← integral_add_left_eq_self (anchored L u x (atFiber u x y)) x]
  have hh (r : ℝ) : anchored L u x (atFiber u x y) (x+r) =
      linearTerm L u x (x+r) / 2 - logTerm L u x y r := by
    simp only [anchored,logTerm,jump,atFiber,add_sub_cancel_left,sub_sub_eq_add_sub]
    rw [add_sub_right_comm]
  simp_rw [hh]
  rw [integral_sub (((linear_int h hu x).comp_add_left x).div_const 2) (log_int h hu x y),
    integral_div,integral_add_left_eq_self (linearTerm L u x)]
  rfl

theorem localH_eq (h : Certificate L) (hu : mapsBox b u) (he : |e| = 1) (x y : ℝ) :
    localH L h0 e u x (atFiber u x y) = H L h0 e u x y := by
  rw [localH,anchored_integral h hu,H,center,edge,atFiber,sub_sub_cancel]
  have he2 : (e:ℂ)^2 = 1 := by
    rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp he with rfl|rfl <;> norm_num
  unfold scale
  push_cast
  have hn : (π:ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp
  ring_nf
  simp only [I_sq,he2]
  ring

theorem edge_deriv (h : Certificate L) (e : ℝ) (u : Cb) (z : ℂ) (t : ℝ) :
    HasDerivAt (edge L e u z) (edgeD L e u z t) t := by
  exact (h.J_deriv t).ofReal_comp.mul (((path_deriv u t).sub_const z).sub_const _)

theorem edge_cont (h : Certificate L) (e : ℝ) (u : Cb) (z : ℂ) :
    Continuous (edgeD L e u z) := by
  have := h.Jprime_continuous
  have := h.J_continuous
  have := path_cont u
  unfold edgeD
  fun_prop

theorem anchor_switch (he : |e| = 1) {x' t : ℝ}
    (ht : x ≤ t) (ht' : t < x') (hs : between e (path u t - z)) :
    anchored L u x z t - anchored L u x' z t = edgeD L e u z t := by
  simp only [anchored,linearTerm,flip,if_pos (sub_nonneg.mpr ht),
    if_neg (not_le.mpr (sub_neg.mpr ht')),edgeD]
  linear_combination (Jprime L t:ℂ) * K_difference he hs

theorem anchor_move (h : Certificate L) (he : |e| = 1) {x' : ℝ}
    (hl : x ≤ x') (hs : ∀ t ∈ Icc x x', between e (path u t-z))
    (hint : Integrable (anchored L u x z) ∨ Integrable (anchored L u x' z)) :
    localH L h0 e u x z = localH L h0 e u x' z := by
  have heq : (fun t => anchored L u x z t - anchored L u x' z t) =
      (Ico x x').indicator (edgeD L e u z) := by
    funext t
    by_cases ht : t < x
    · rw [indicator_of_notMem (show t ∉ Ico x x' from fun h => ht.not_ge h.1)]
      simp [anchored,linearTerm,flip,not_le.mpr ht,not_le.mpr (ht.trans_le hl)]
    by_cases ht' : t < x'
    · rw [indicator_of_mem (show t ∈ Ico x x' from ⟨not_lt.mp ht,ht'⟩)]
      exact anchor_switch he (not_lt.mp ht) ht' (hs t ⟨not_lt.mp ht,ht'.le⟩)
    rw [indicator_of_notMem (show t ∉ Ico x x' from fun h => ht' h.2)]
    simp [anchored,linearTerm,flip,not_lt.mp ht,not_lt.mp ht']
  have hi0 : Integrable (fun t => anchored L u x z t - anchored L u x' z t) := by
    rw [heq,integrable_indicator_iff measurableSet_Ico]
    exact (edge_cont h e u z).integrableOn_Icc.mono_set Ico_subset_Icc_self
  change Integrable (anchored L u x z - anchored L u x' z) at hi0
  have hi : Integrable (anchored L u x z) := hint.elim id fun hi' => by
    simpa only [sub_add_cancel] using hi0.add hi'
  have hi' : Integrable (anchored L u x' z) := by
    simpa only [sub_sub_cancel] using hi.sub hi0
  have hh : (∫ t, anchored L u x z t) - (∫ t, anchored L u x' z t) =
      edge L e u z x' - edge L e u z x := by
    rw [← integral_sub hi hi',heq,integral_indicator measurableSet_Ico,
      integral_Ico_eq_integral_Ioc,← intervalIntegral.integral_of_le hl]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ => edge_deriv h e u z t) ((edge_cont h e u z).intervalIntegrable x x')
  unfold localH
  congr 2
  linear_combination hh

end TetrationEnergy.Single.Weld

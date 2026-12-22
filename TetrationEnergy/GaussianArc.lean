import TetrationEnergy.SeamError

/-! 이차 장벽의 감쇠 폭까지 적분해 k의 제곱근만큼 더 얻는다. -/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Seam
open Set Sector MeasureTheory Jets RealScale

def bell (v t : ℝ) := v^2*t * Real.exp (-(v^2*t^2)/2)

theorem bell_int (v : ℝ) : (∫ t in unitI, bell v t) ≤ 1 := by
  let F (t : ℝ) := -Real.exp (-(v^2*t^2)/2)
  have hd (t : ℝ) : HasDerivAt F (bell v t) t := by
    have h := (((((hasDerivAt_id' t).pow 2).const_mul (v^2)).neg.div_const 2).exp).neg
    convert h using 1 <;> try rfl
    simp only [bell,Pi.neg_apply,Pi.pow_apply]
    ring
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
      ((show Continuous (bell v) by unfold bell; fun_prop).intervalIntegrable _ _)]
  simp only [F,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,mul_zero,neg_zero,
    zero_div,Real.exp_zero]
  linarith [Real.exp_pos (-(v^2*1^2)/2)]

private lemma shape {v t : ℝ} (ht : 0 ≤ t) :
    v^2*t^2*v ≤ bell v t * Real.exp (v^2*t^2) := by
  have h : v*t ≤ Real.exp (-(v^2*t^2)/2 + v^2*t^2) := by
    apply le_trans _ (Real.add_one_le_exp _)
    nlinarith [sq_nonneg (v*t-1)]
  unfold bell
  rw [mul_assoc (v^2*t),← Real.exp_add]
  exact (le_of_eq (show v^2*t^2*v = v^2*t*(v*t) by ring)).trans
    (mul_le_mul_of_nonneg_left h (by positivity))

variable {k : ℕ} {M H c : ℝ}

theorem gaussian_bound {F : ℝ → ℂ} (hk : 0 < k) (hc : 0 < c)
    (hH : 0 ≤ H) (hM : 0 ≤ M) (hi : IntegrableOn F unitI)
    (h : ∀ t ∈ unitI, ‖F t‖ * Real.exp (k*(c*t^2)) ≤ H * (c*t^2) * M) :
    ‖∫ t in unitI, F t‖ * (k * Real.sqrt k) ≤ H * M / Real.sqrt c := by
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  let v := Real.sqrt k * Real.sqrt c
  have hv : 0 < v := by unfold v; positivity
  have he : v^2 = k*c := by unfold v; rw [mul_pow,Real.sq_sqrt hk'.le,Real.sq_sqrt hc.le]
  have pt (t : ℝ) (ht : t ∈ unitI) :
      ‖F t‖ * (k*v) ≤ H * M * bell v t := by
    apply le_of_mul_le_mul_right _ (Real.exp_pos (v^2*t^2))
    calc
      _ = (‖F t‖ * Real.exp (k*(c*t^2))) * (k*v) := by rw [he,mul_assoc (k:ℝ) c]; ring
      _ ≤ H * (c*t^2) * M * (k*v) := mul_le_mul_of_nonneg_right (h t ht) (by positivity)
      _ = H * M * (v^2*t^2*v) := by rw [he]; ring
      _ ≤ _ := by
        rw [mul_assoc (H*M)]
        exact mul_le_mul_of_nonneg_left (shape ht.1) (by positivity)
  have H1 : IntegrableOn (fun t => ‖F t‖ * (k*v)) unitI := hi.norm.mul_const _
  have H2 : IntegrableOn (fun t => H*M*bell v t) unitI :=
    (show Continuous (fun t => H*M*bell v t) by unfold bell; fun_prop).continuousOn.integrableOn_Icc
  have hi' := setIntegral_mono_on H1 H2 measurableSet_Icc pt
  rw [integral_mul_const,integral_const_mul] at hi'
  rw [le_div_iff₀ (Real.sqrt_pos.mpr hc),mul_assoc, mul_assoc (k:ℝ)]
  exact (mul_le_mul_of_nonneg_right (norm_integral_le_integral_norm _)
    (show 0 ≤ k*v by positivity)).trans (hi'.trans
      (mul_le_of_le_one_right (by positivity) (bell_int v)))

theorem arc_gain {L : ℝ} {a : ℕ → ℂ} (E : Arc k L a M H)
    (hk : 0 < k) (hH : 0 ≤ H) (hM : 0 ≤ M) :
    ‖E.residue‖ * (k * Real.sqrt k) ≤
      H * M / Real.sqrt (E.q * ((L:ℂ)*E.P).re * E.s^2) := by
  have hs : E.s ≠ 0 := right_ne_zero_of_mul (ne_of_lt E.radius.inward)
  have hc := mul_pos (mul_pos E.pos E.radius.positive) (sq_pos_of_ne_zero hs)
  apply gaussian_bound hk hc hH hM E.data.int
  intro t ht
  have h := weighted_max E.data.bounded E.data.holJ E.data.holW
    (fun z hz => boundary_weight (norm_nonneg _) (E.data.edge z hz)) (E.data.inside t ht)
  have he : (E.data.W (E.data.path t)).re = E.q * ((L:ℂ)*E.P).re * E.s^2 * t^2 := by
    change ((E.q:ℂ) * barrier _ _ (line E.P E.s t)).re = _
    rw [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,line_weight]
    ring
  rw [he] at h
  change ‖E.K t * E.data.J (E.data.path t)‖ * _ ≤ _
  rw [norm_mul, mul_assoc]
  exact mul_le_mul ((E.kernel t ht).trans (le_of_eq (by ring))) h (by positivity)
    (mul_nonneg hH (mul_nonneg hc.le (sq_nonneg t)))


variable {Y L m β : ℝ} {a b : Corner Y L m} {C : ℝ} {T : Set ℂ} {A : Abel} {G : ℂ → ℂ}

theorem one_end (a : Corner Y L m) (hy : 0 < Y) (hh : 0 ≤ H) (hβ : 0 < β) :
    ∃ R : ℝ, ∀ k : ℕ, 3 ≤ k → ∀ u : Space k, energy Y⁻¹ u ≤ (Real.log k)^2 →
      (∀ z ∈ rim a.P L a.s, ‖Jk u L m z‖ ≤ cost Y L m * Real.log k / Real.exp (k*β)) →
      ∀ c : Cylinder, ContinuousOn c.kernel unitI →
      2*c.C^5 ≤ H*((L:ℂ)*a.P).re*a.s^2 →
      ‖a.integral c u‖ * (k * Real.sqrt k) ≤ R * Real.log k := by
  have hw : 0 ≤ a.weight := by unfold Corner.weight; positivity
  let q := β / (1 + a.weight)
  have hq : 0 < q := by unfold q; positivity
  have cap : q * a.weight ≤ β :=
    (mul_le_mul_of_nonneg_left (show a.weight ≤ 1+a.weight by linarith) hq.le).trans
      (div_mul_cancel₀ _ (by positivity)).le
  refine ⟨(H/q)*cost Y L m / Real.sqrt (q*((L:ℂ)*a.P).re*a.s^2),?_⟩
  intro k hk u he ho c hc hC
  let E : Arc k L (taylor u m) (cost Y L m * Real.log k) (H/q) :=
    { P := a.P
      s := a.s
      q := q
      b := β
      B := rawBudget Y * Real.log k
      K := c.kernel
      radius := a.radius
      pos := hq
      cap := cap
      size := by rw [a.height]; exact polynomial_bound hy u hk he m
      scale := by rw [a.height, a.center]; unfold cost; exact le_of_eq (by ring)
      outer := by
        rw [a.center]
        intro z hz hr
        exact ho z ⟨hz,Metric.mem_sphere.mpr ((dist_eq_norm _ _).trans hr)⟩
      continuous := hc
      kernel := fun t ht => by
        rw [div_mul_cancel₀ _ hq.ne']
        exact (c.estimate ht).trans (mul_le_mul_of_nonneg_right hC (sq_nonneg _)) }
  have hg := arc_gain E (by omega) (div_nonneg hh hq.le) (cost_nonneg hy L m hk)
  change ‖∫ t in unitI, c.kernel t * defect k (a.P.re:ℂ) (taylor u m) L
    (line a.P a.s t)‖ * _ ≤ H / q * (cost Y L m * Real.log k) /
      Real.sqrt (q*((L:ℂ)*a.P).re*a.s^2) at hg
  rw [a.center] at hg
  exact hg.trans (le_of_eq (by ring))

end TetrationEnergy.Seam

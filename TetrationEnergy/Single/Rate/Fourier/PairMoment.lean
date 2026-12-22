import TetrationEnergy.Single.Rate.Basic

/-!
# The correction to the signed boundary form

The common profile cancels inside the field difference. In the other
factor it gives one term with the same sign on both arcs, since the
order of the fields and the sign of the disk factor change together.
The extra power of the circle variable shifts the moment index by one.
-/

set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Rate
open Set Filter Topology Metric Real MeasureTheory
open scoped ComplexConjugate

variable {n j : ℕ} {L T d a b t : ℝ} {X S F G A : ℂ → ℂ}

private theorem pair_reflect (hs : CornerControl T d S) :
    CornerControl T d (fun z => S (conj z)) := by
  obtain ⟨C,_,hc⟩ := hs.bound
  refine ⟨hs.1.comp Complex.continuous_conj.continuousOn
    (fun _ hz => Contour.conj_away hz),fun _ _ => ⟨C,?_⟩⟩
  filter_upwards [self_mem_nhdsWithin] with z hz
  simpa only [Contour.factor_norm_conj] using hc _ (Contour.conj_away hz)

/-- On the boundary the product has integrable exponent `1-2d`. -/
theorem pair_moment_integrable (hT : T ∈ Ioo (0:ℝ) π) (hd : d < 1)
    (hs : CornerControl T (1-d) S) (ha : CornerControl T (1/2-d) A) (j : ℕ) :
    IntervalIntegrable (moment T S A j) volume (-T) T ∧
    IntervalIntegrable (moment T S A j) volume T (2*π-T) := by
  have hc : CornerControl T (1-2*d)
      (fun z => z^(j+1) * S (conj z) / Contour.root T z * A z) := by
    have hh := (pair_reflect hs).continuousOn_mul
      (show ContinuousOn (fun z : ℂ => z^(j+1)) (closedBall 0 1) by fun_prop)
    have h := Contour.control_mul (Contour.control_mul hh (Contour.control_inv_root T)) ha
    rw [show 1-d + -(1/2) + (1/2-d) = 1-2*d by ring] at h
    exact h.congr (fun z _ => by dsimp only; rw [div_eq_mul_inv])
  exact ⟨Contour.control_interval hc hT (by linarith) (by linarith [hT.1])
      (fun _ ht => Contour.right_away hT ht),
    Contour.control_interval hc hT (by linarith) (by linarith [hT.2])
      (fun _ ht => Contour.left_away hT ht)⟩

private theorem pair_moment_eq (hz : circleMap 0 1 t ∈ away T) (S : ℂ → ℂ)
    (he : ∀ z : ℂ, z^j * A z = conj (F (conj z) - G (conj z)) / Contour.root T z) :
    moment T S A j t =
      let z := circleMap 0 1 t
      z / diskFactor T z * (S (conj z) * conj (F (conj z) - G (conj z))) := by
  let z := circleMap 0 1 t
  change z^(j+1) * S (conj z) / Contour.root T z * A z =
    z / diskFactor T z * (S (conj z) * conj (F (conj z) - G (conj z)))
  calc
    _ = z * (S (conj z) / Contour.root T z) * (z^j * A z) := by rw [pow_succ]; ring
    _ = _ := by
      rw [he,← Contour.root_sq (z := z) hz]
      simp only [sq,div_eq_mul_inv,mul_inv_rev]
      ring

private theorem pair_weighted (T t : ℝ) (F G S : ℂ → ℂ) :
    Arc.weighted T (Arc.form (F-S) (G-S)) t =
      Arc.weighted T (Arc.form F G) t -
        (let w := circleMap 0 1 (-t)
         ((‖diskFactor T w‖ : ℂ)⁻¹ * (S w * conj (F w - G w))).re) := by
  rw [Contour.weighted_pair,Contour.weighted_pair]
  dsimp only [Pi.sub_apply]
  rw [sub_sub_sub_cancel_right,sub_mul,mul_sub,Complex.sub_re]

private theorem pair_left (hT : T ∈ Ioo (0:ℝ) π) (ht : t ∈ Ioo T (2*π-T))
    (he : ∀ z : ℂ, z^j * A z = conj (F (conj z) - G (conj z)) / Contour.root T z) :
    Arc.weighted T (Arc.form (F-S) (G-S)) t =
      Arc.weighted T (Arc.form F G) t + (moment T S A j t).re := by
  rw [pair_weighted,pair_moment_eq (Contour.left_away hT ht) S he]
  dsimp only
  rw [Contour.sign_left hT ht,conj_circleMap_zero,neg_mul,Complex.neg_re,sub_eq_add_neg]

private theorem pair_right (hT : T ∈ Ioo (0:ℝ) π) (ht : t ∈ Ioo (-T) T)
    (he : ∀ z : ℂ, z^j * A z = conj (F (conj z) - G (conj z)) / Contour.root T z) :
    Arc.weighted T (Arc.form (G-S) (F-S)) t =
      Arc.weighted T (Arc.form G F) t + (moment T S A j t).re := by
  rw [pair_weighted,pair_moment_eq (Contour.right_away hT ht) S he]
  dsimp only
  rw [Contour.sign_right hT ht,conj_circleMap_zero,← neg_sub (F _) (G _),map_neg,mul_neg,mul_neg,Complex.neg_re,sub_neg_eq_add]

private theorem pair_arc_integral {f g : ℝ → ℝ} {m : ℝ → ℂ}
    (hab : a ≤ b) (hf : IntervalIntegrable f volume a b) (hm : IntervalIntegrable m volume a b)
    (he : ∀ t ∈ Ioo a b, g t = f t + (m t).re) :
    (∫ t in a..b, g t) = (∫ t in a..b, f t) + (∫ t in a..b, m t).re := by
  have hr : IntervalIntegrable (fun t => (m t).re) volume a b := ⟨hm.1.re,hm.2.re⟩
  rw [intervalIntegral.integral_congr_Ioo_of_le hab
    (g := fun t => f t + (m t).re) he,intervalIntegral.integral_add hf hr]
  exact congrArg ((∫ t in a..b, f t) + ·) (Complex.reCLM.intervalIntegral_comp_comm hm)

/-- The two subtracted profiles contribute just one complete-circle moment. -/
theorem pair_shift (hL : 0 < L) (hx : DiskGeometry T d X)
    (hs : CornerControl T (1-d) S) (ha : CornerControl T (1/2-d) A) (v : Data n)
    (he : ∀ z : ℂ, z^(n+1) * A z =
      conj (pull v.A X (conj z) - pull v.B (image L X) (conj z)) / Contour.root T z) :
    Arc.angularForm T (first X S v) (second L X S v) =
      Arc.angularForm T (pull v.A X) (pull v.B (image L X)) +
      (∫ t in (-T)..(2*π-T), moment T S A (n+1) t).re := by
  obtain ⟨il,ir⟩ := Arc.pairing_integrable hx hL v
  obtain ⟨jr,jl⟩ := pair_moment_integrable hx.angle hx.exponent hs ha (n+1)
  have hl := pair_arc_integral (by linarith [hx.angle.2]) il jl
    (fun _ ht => pair_left hx.angle ht he)
  have hr := pair_arc_integral (by linarith [hx.angle.1]) ir jr
    (fun _ ht => pair_right hx.angle ht he)
  rw [first,second,Arc.angularForm,Arc.angularForm,hl,hr,
    ← intervalIntegral.integral_add_adjacent_intervals jr jl,Complex.add_re]
  ring

end TetrationEnergy.Single.Rate

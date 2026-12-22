import TetrationEnergy.Single.Orbit.OrbitLog
import TetrationEnergy.Single.Geometry.MapsSegment

/-! The actual projection in the physical plane.  The logarithm is
single-valued before quotienting. Its differential is the logarithmic
derivative of W. -/

set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Orbit
open Set Complex Fixed Warp Filter Topology Relation
open scoped Real ComplexConjugate

variable {L T : ℝ} {σ ψ D : ℂ → ℂ} {z w x y : ℂ}

def slot (L T : ℝ) (σ : ℂ → ℂ) := Function.invFunOn (J₀ L) (regionU σ T)

def logW (L T : ℝ) (σ ψ : ℂ → ℂ) := lifted L ψ ∘ slot L T σ

def W (L T : ℝ) (σ ψ : ℂ → ℂ) := exp ∘ logW L T σ ψ

theorem W_ne (L T : ℝ) (σ ψ : ℂ → ℂ) (x : ℂ) : W L T σ ψ x ≠ 0 := exp_ne_zero _

theorem eqv_chain {X : ℂ → ℂ} (q : ReflTransGen (link L X) x y) : EqvGen (link L X) x y := by
  induction q with
  | refl => exact .refl _
  | tail _ h ih => exact .trans _ _ _ ih (.rel _ _ h)

theorem Route.start_nonneg (q : Route L z w) (h : 0 ≤ z.im) : z = w := by
  cases q with
  | refl => rfl
  | step _ hi => exact (hi.not_ge h).elim

namespace Shape
variable (s : Shape L T σ)
include s

theorem X_regular_disk : Regular (Maps.X L T σ) :=
  ⟨fun _ hw => (s.X_analytic (ball_subset_away _ hw)).differentiableAt.differentiableWithinAt,
    fun _ hw => s.X_regular (ball_subset_away _ hw)⟩

theorem open_region : IsOpen (region L (Maps.X L T σ)) :=
  region_open s.certificate.root.Lpos s.X_regular_disk

theorem J_mem (hz : z ∈ regionU σ T) : J₀ L z ∈ region L (Maps.X L T σ) := by
  rw [s.region_eq]
  exact mem_image_of_mem _ hz

theorem slot_J (hz : z ∈ regionU σ T) : slot L T σ (J₀ L z) = z :=
  s.J_inj.leftInvOn_invFunOn hz

theorem slot_deriv (hz : z ∈ regionU σ T) :
    HasStrictDerivAt (slot L T σ) (deriv (J₀ L) z)⁻¹ (J₀ L z) := by
  apply (Maps.J_analytic L (s.regularU hz)).hasStrictDerivAt.to_local_left_inverse
    (Maps.J_regular s.certificate (s.regularU hz))
  filter_upwards [s.openU.eventually_mem hz] with v hv using s.slot_J hv

theorem logW_J (ψ : ℂ → ℂ) (hz : z ∈ regionU σ T) :
    logW L T σ ψ (J₀ L z) = lifted L ψ z := by rw [logW,Function.comp_apply,s.slot_J hz]

theorem W_J (ψ : ℂ → ℂ) (hz : z ∈ regionU σ T) :
    W L T σ ψ (J₀ L z) = exp (lifted L ψ z) := congrArg exp (s.logW_J ψ hz)

theorem logW_deriv (p : Sewing L ψ D) (hz : z ∈ regionU σ T) :
    HasDerivAt (logW L T σ ψ) (deriv (lifted L ψ) z * (deriv (J₀ L) z)⁻¹) (J₀ L z) := by
  have hd := (s.lifted_regular p hz).1.hasDerivAt
  exact hd.comp_of_eq _ (s.slot_deriv hz).hasDerivAt (s.slot_J hz).symm

theorem logW_regular (p : Sewing L ψ D) (hx : x ∈ region L (Maps.X L T σ)) :
    DifferentiableAt ℂ (logW L T σ ψ) x ∧ deriv (logW L T σ ψ) x ≠ 0 := by
  rw [s.region_eq] at hx
  obtain ⟨z,hz,rfl⟩ := hx
  have hd := s.logW_deriv p hz
  exact ⟨hd.differentiableAt,hd.deriv.trans_ne (mul_ne_zero (s.lifted_regular p hz).2
    (inv_ne_zero (Maps.J_regular s.certificate (s.regularU hz))))⟩

theorem W_deriv (p : Sewing L ψ D) (hx : x ∈ region L (Maps.X L T σ)) :
    HasDerivAt (W L T σ ψ) (W L T σ ψ x * deriv (logW L T σ ψ) x) x :=
  (s.logW_regular p hx).1.hasDerivAt.cexp

theorem W_diff (p : Sewing L ψ D) : DifferentiableOn ℂ (W L T σ ψ) (region L (Maps.X L T σ)) :=
  fun _ hx => (s.W_deriv p hx).differentiableAt.differentiableWithinAt

theorem W_reg (p : Sewing L ψ D) (hx : x ∈ region L (Maps.X L T σ)) : deriv (W L T σ ψ) x ≠ 0 :=
  (s.W_deriv p hx).deriv.trans_ne (mul_ne_zero (W_ne _ _ _ _ _) (s.logW_regular p hx).2)

theorem W_speed (p : Sewing L ψ D) (hx : x ∈ region L (Maps.X L T σ)) :
    logSpeed (W L T σ ψ) x = deriv (logW L T σ ψ) x := by
  rw [logSpeed,(s.W_deriv p hx).deriv,mul_div_cancel_left₀ _ (W_ne _ _ _ _ _)]

theorem logW_step (ψ : ℂ → ℂ) (hx : x ∈ Maps.X L T σ '' disk) :
    logW L T σ ψ (exp (L*x)) = logW L T σ ψ x + period := by
  rw [s.X_image] at hx
  obtain ⟨z,hz,rfl⟩ := hx
  have he : exp (L*J₀ L z) = J₀ L (advance L z) :=
    s.certificate.G_seam (zone_chart (s.U_zone (s.subX hz)))
  rw [he,s.logW_J ψ (s.subY (s.advance_X.mapsTo hz)),s.logW_J ψ (s.subX hz)]
  exact lifted_advance s.certificate ψ (s.X_basin hz)

theorem W_periodic (ψ : ℂ → ℂ) (hx : x ∈ Maps.X L T σ '' disk) :
    W L T σ ψ (exp (L*x)) = W L T σ ψ x := by
  simp only [W,Function.comp_apply,s.logW_step ψ hx,period]
  exact Complex.exp_periodic _

theorem link_step (hz : z ∈ regionX σ T) :
    link L (Maps.X L T σ) (J₀ L z) (J₀ L (advance L z)) := by
  refine ⟨?_,(s.certificate.G_seam (zone_chart (s.U_zone (s.subX hz)))).symm⟩
  rw [s.X_image]
  exact mem_image_of_mem _ hz

theorem chain (p : Route L z w) (hz : z ∈ regionU σ T) (hw : w ∈ regionU σ T) :
    ReflTransGen (link L (Maps.X L T σ)) (J₀ L z) (J₀ L w) := by
  induction p with
  | refl => exact .refl
  | step _ hi p ih =>
    have hx := s.must_X hz hi p hw
    exact .head (s.link_step hx) (ih (s.subY (s.advance_X.mapsTo hx)) hw)

theorem link_lower (hz : z ∈ regionU σ T) :
    ReflTransGen (link L (Maps.X L T σ)) (J₀ L (lower L z)) (J₀ L z) := by
  rw [lower]
  split
  · exact .refl
  · rename_i hi
    obtain ⟨hx,he⟩ := s.back_Y (s.high_Y hz (le_of_not_gt hi))
    have h := s.link_step hx
    rw [he] at h
    exact .single h

theorem directed (hz : z ∈ regionU σ T) (hw : w ∈ regionU σ T)
    (q : Route L (lower L z) (lower L w)) :
    ReflTransGen (link L (Maps.X L T σ)) (J₀ L z) (J₀ L w) ∨
    ReflTransGen (link L (Maps.X L T σ)) (J₀ L w) (J₀ L z) := by
  rcases lt_or_ge z.im (θ L) with hi|hi
  · have ha := s.chain q (s.lower_mem hz).1 (s.lower_mem hw).1
    rw [show lower L z = z from if_pos hi] at ha
    exact Or.inl (ha.trans (s.link_lower hw))
  · have he := q.start_nonneg (by rw [lower,if_neg hi.not_gt]; exact (s.high_back hz hi).1)
    rcases lt_or_ge w.im (θ L) with hj|hj
    · have ha := s.link_lower hz
      rw [he,show lower L w = w from if_pos hj] at ha
      exact Or.inr ha
    · rw [lower,if_neg hi.not_gt,lower,if_neg hj.not_gt] at he
      have eq := congrArg (advance L) he
      rw [(s.back_Y (s.high_Y hz hi)).2,(s.back_Y (s.high_Y hw hj)).2] at eq
      subst w
      exact Or.inl .refl

/-- Even the directed graph of elementary identifications is sufficient,
up to reversing the two endpoints. -/
theorem W_ordered (p : Sewing L ψ D) (hx : x ∈ region L (Maps.X L T σ))
    (hy : y ∈ region L (Maps.X L T σ)) (he : W L T σ ψ x = W L T σ ψ y) :
    ReflTransGen (link L (Maps.X L T σ)) x y ∨ ReflTransGen (link L (Maps.X L T σ)) y x := by
  rw [s.region_eq] at hx hy
  obtain ⟨z,hz,rfl⟩ := hx
  obtain ⟨w,hw,rfl⟩ := hy
  rw [s.W_J ψ hz,s.W_J ψ hw] at he
  rcases s.compare p hz hw he with q|q
  · exact s.directed hz hw q
  · exact (s.directed hw hz q).symm

/-- Equality in the punctured plane generates only the prescribed links,
including when an orbit travels outside the two charts before landing. -/
theorem W_fibers (p : Sewing L ψ D) (hx : x ∈ region L (Maps.X L T σ))
    (hy : y ∈ region L (Maps.X L T σ)) (he : W L T σ ψ x = W L T σ ψ y) :
    Relation.EqvGen (link L (Maps.X L T σ)) x y := by
  rcases s.W_ordered p hx hy he with q|q
  · exact eqv_chain q
  · exact .symm _ _ (eqv_chain q)

end Shape
end TetrationEnergy.Single.Orbit

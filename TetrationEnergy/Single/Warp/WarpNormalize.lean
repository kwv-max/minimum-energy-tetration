import TetrationEnergy.Single.Warp.WarpInverse

/-! Pure imaginary translations of both boundary graphs, with unchanged
target strip. Normalization and the boundary welding identity in §2. -/

set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Warp
open Set Real
open Complex (I)
open scoped ComplexConjugate

variable {σ : ℂ → ℂ} {b t τ : ℝ → ℝ} {a l h θ c : ℝ} {z w : ℂ}

/-- Upper edge of a fundamental domain. -/
def upper (τ : ℝ → ℝ) (x : ℝ) := τ x + 2*π

theorem vertical_of_period (hb : Continuous τ)
    (hc : ContinuousOn σ (closedBand τ (upper τ)))
    (hd : DifferentiableOn ℂ σ (band τ (upper τ)))
    (ha : 0 < a) (hl : ∀ v ∈ band τ (upper τ), a ≤ (deriv σ v).re) :
    Vertical τ (upper τ) a σ :=
  ⟨hb,hb.add continuous_const,fun _ => lt_add_of_pos_right _ (by positivity),
    hc,hd,ha,hl⟩

def move (c : ℝ) (b : ℝ → ℝ) (x : ℝ) := b x + c

def translate (c : ℝ) (σ : ℂ → ℂ) (z : ℂ) := σ (z - (c:ℂ)*I)

theorem move_upper (c : ℝ) (τ : ℝ → ℝ) : move c (upper τ) = upper (move c τ) := by
  funext x
  exact add_right_comm _ _ _

theorem translate_mem :
    z - (c:ℂ)*I ∈ band b t ↔ z ∈ band (move c b) (move c t) := by
  simp only [band,move,mem_setOf_eq,mem_Ioo,Complex.sub_re,Complex.sub_im,
    Complex.mul_I_re,Complex.mul_I_im,Complex.ofReal_im,Complex.ofReal_re,neg_zero,
    sub_zero,lt_sub_iff_add_lt,sub_lt_iff_lt_add]

theorem translate_mem_closed :
    z - (c:ℂ)*I ∈ closedBand b t ↔ z ∈ closedBand (move c b) (move c t) := by
  simp only [closedBand,move,mem_setOf_eq,mem_Icc,Complex.sub_re,Complex.sub_im,
    Complex.mul_I_re,Complex.mul_I_im,Complex.ofReal_im,Complex.ofReal_re,neg_zero,
    sub_zero,le_sub_iff_add_le,sub_le_iff_le_add]

theorem translate_edge (c : ℝ) (σ : ℂ → ℂ) (b : ℝ → ℝ) (x : ℝ) :
    vertical (translate c σ) x (move c b x) = vertical σ x (b x) := by
  simp [vertical,move,translate,point,add_mul,← add_assoc]

theorem FlatBoundary.translate (hf : FlatBoundary σ b t l h) (c : ℝ) :
    FlatBoundary (Warp.translate c σ) (move c b) (move c t) l h := by
  intro x
  rw [translate_edge,translate_edge]
  exact hf x

namespace Vertical
variable (v : Vertical b t a σ)
include v

theorem translate_deriv (hz : z ∈ band (move c b) (move c t)) :
    HasStrictDerivAt (translate c σ) (deriv σ (z - (c:ℂ)*I)) z := by
  have hd : HasStrictDerivAt (fun u : ℂ => u - (c:ℂ)*I) 1 z := by
    simpa only [sub_eq_add_neg,id_eq] using (hasStrictDerivAt_id z).add_const (-((c:ℂ)*I))
  have he := (v.strict_deriv (translate_mem.mpr hz)).comp_of_eq _ hd rfl
  rw [mul_one] at he
  exact he

theorem translated (c : ℝ) :
    Vertical (move c b) (move c t) a (translate c σ) := by
  refine ⟨v.bottom.add continuous_const,v.top.add continuous_const,
    fun x => add_lt_add_left (v.ordered x) c,?_,?_,v.positive,?_⟩
  · exact v.continuous.comp (continuous_id.sub continuous_const).continuousOn
      (fun _ hz => translate_mem_closed.mpr hz)
  · exact fun _ hz => (v.translate_deriv hz).hasDerivAt.differentiableAt.differentiableWithinAt
  · intro u hu
    rw [(v.translate_deriv hu).hasDerivAt.deriv]
    exact v.lower _ (translate_mem.mpr hu)

theorem chi_translated (hf : FlatBoundary σ b t l h) (c : ℝ) (hw : w ∈ closedFlat l h) :
    chi (translate c σ) (move c b) (move c t) w = chi σ b t w + (c:ℂ)*I := by
  obtain ⟨hz,he⟩ := v.chi_closed_spec hf hw
  have hm : chi σ b t w + (c:ℂ)*I ∈ closedBand (move c b) (move c t) :=
    translate_mem_closed.mp (by rwa [add_sub_cancel_right])
  have h' := (v.translated c).chi_closed_left (hf.translate c) hm
  rwa [translate,add_sub_cancel_right,he] at h'

theorem normalized (hf : FlatBoundary σ b t l h)
    (hb : ∀ x, b (-x) = b x) (ht : ∀ x, t (-x) = t x)
    (hs : ∀ u ∈ closedBand b t, σ (-conj u) = -conj (σ u))
    (hp : π ∈ Icc l h) :
    ∃ c : ℝ, chi (translate c σ) (move c b) (move c t) (point 0 π) = point 0 π := by
  refine ⟨π - (chi σ b t (point 0 π)).im,?_⟩
  rw [v.chi_translated hf _ (point_closedFlat.mpr hp)]
  apply Complex.ext
  · simp [v.chi_axis hf hb ht hs hp]
  · simp

end Vertical

namespace Vertical
variable (v : Vertical τ (upper τ) a σ) (hf : FlatBoundary σ τ (upper τ) θ (2*π))
include v hf

/-- Recover the two boundary identities from their parametrization by γ. -/
theorem seam_at {r s : ℝ} (hz : z.im = upper τ z.re)
    (ht : σ z = point r (2*π)) (hb : σ (z - 2*(π:ℂ)*I) = point s θ) :
    chi σ τ (upper τ) (point r (2*π)) = chi σ τ (upper τ) (point s θ) + 2*(π:ℂ)*I := by
  have htop : z ∈ closedBand τ (upper τ) := by
    change z.im ∈ Icc _ _
    rw [hz]
    exact right_mem_Icc.mpr (v.ordered _).le
  have hbot : z - 2*(π:ℂ)*I ∈ closedBand τ (upper τ) := by
    have h' : z.im - 2*π = τ z.re := by rw [hz,upper,add_sub_cancel_right]
    simpa [closedBand,h'] using (left_mem_Icc.mpr (v.ordered z.re).le)
  rw [← ht,← hb,v.chi_closed_left hf htop,v.chi_closed_left hf hbot,sub_add_cancel]

theorem normalized_seam (he : ∀ x, τ (-x) = τ x)
    (hs : ∀ u ∈ closedBand τ (upper τ), σ (-conj u) = -conj (σ u))
    (hθ : θ ≤ π) {γ : ℝ → ℂ} {g : ℝ → ℝ}
    (hg : ∀ r, (γ r).im = upper τ (γ r).re)
    (ht : ∀ r, σ (γ r) = point r (2*π))
    (hb : ∀ r, σ (γ r - 2*(π:ℂ)*I) = point (g r) θ) :
    ∃ c : ℝ, let χ := chi (translate c σ) (move c τ) (upper (move c τ))
             χ (point 0 π) = point 0 π ∧
             (∀ r, χ (point r (2*π)) = χ (point (g r) θ) + 2*(π:ℂ)*I) ∧
             (∀ r, χ (point r (2*π)) = γ r + (c:ℂ)*I) := by
  obtain ⟨c,hc⟩ := v.normalized hf he (fun x => by simp [upper,he]) hs
    ⟨hθ,by linarith [Real.pi_pos]⟩
  refine ⟨c,?_⟩
  dsimp only
  rw [← move_upper]
  have htop (r : ℝ) : point r (2*π) ∈ closedFlat θ (2*π) :=
    point_closedFlat.mpr (right_mem_Icc.mpr (v.target_order hf).le)
  have hbot (r : ℝ) : point r θ ∈ closedFlat θ (2*π) :=
    point_closedFlat.mpr (left_mem_Icc.mpr (v.target_order hf).le)
  refine ⟨hc,fun r => ?_,fun r => ?_⟩
  · rw [v.chi_translated hf c (htop r),v.chi_translated hf c (hbot (g r)),
      v.seam_at hf (hg r) (ht r) (hb r),add_right_comm]
  · have hm : γ r ∈ closedBand τ (upper τ) := by
      change (γ r).im ∈ Icc _ _
      rw [hg]
      exact right_mem_Icc.mpr (v.ordered _).le
    rw [v.chi_translated hf c (htop r),← ht r,v.chi_closed_left hf hm]

end Vertical
end TetrationEnergy.Single.Warp

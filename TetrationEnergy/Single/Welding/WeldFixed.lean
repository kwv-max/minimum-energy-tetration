import TetrationEnergy.Single.Welding.WeldOperator

/-! Existence and uniqueness of the seam parametrization in the
complete space of bounded continuous functions. -/
noncomputable section
namespace TetrationEnergy.Single.Weld
open Set Complex Filter Topology Fixed
open scoped Real NNReal

variable {b : Box} {L e h0 : ℝ} {u : Cb}

def admissible (b : Box) : Set Cb := {u | mapsBox b u}

theorem closed_admissible (b : Box) : IsClosed (admissible b) := by
  unfold admissible mapsBox
  rw [setOf_forall]
  refine isClosed_iInter fun x => ?_
  have hc : Continuous (fun v : Cb => v x) := continuous_eval_const x
  exact (isClosed_le continuous_const (continuous_re.comp hc)).inter
    ((isClosed_le (continuous_re.comp hc) continuous_const).inter
      (isClosed_le (continuous_im.comp hc).abs continuous_const))

theorem mapsBox.norm_le {w : ℝ → ℂ} (h : mapsBox b w) (x : ℝ) :
    ‖w x‖ ≤ |b.lo| + |b.hi| + b.width := by
  refine (norm_le_abs_re_add_abs_im _).trans (add_le_add ?_ (h x).2.2)
  rw [abs_le]
  exact ⟨by linarith [(h x).1,neg_le_abs b.lo,abs_nonneg b.hi],
    by linarith [(h x).2.1,le_abs_self b.hi,abs_nonneg b.lo]⟩

def iteration (h : Certificate L) (he : |e| = 1) (hb : Bounds b h0)
    (v : admissible b) : admissible b := by
  have hv : mapsBox b v.val := v.property
  have hm := step_maps h hv he hb
  let B := |b.lo| + |b.hi| + b.width
  have hc : Continuous (step L h0 e v.val) :=
    (H_cont h hv h0 e).comp (continuous_id'.prodMk continuous_const)
  exact ⟨BoundedContinuousFunction.mkOfBound ⟨_,hc⟩ (B+B)
    (fun x y => (dist_le_norm_add_norm _ _).trans
      (add_le_add (hm.norm_le x) (hm.norm_le y))),hm⟩

theorem contracting (h : Certificate L) (he : |e| = 1) (hb : Bounds b h0) :
    ContractingWith (⟨b.ratio,b.ratio_pos.le⟩ : ℝ≥0) (iteration h he hb) := by
  refine ⟨hb.strict,LipschitzWith.of_dist_le_mul fun u v => ?_⟩
  change dist (iteration h he hb u).val (iteration h he hb v).val ≤
    b.ratio * dist u.val v.val
  rw [dist_eq_norm_sub,dist_eq_norm_sub]
  apply BoundedContinuousFunction.norm_le_of_nonempty.mpr
  intro x
  exact H_pair (h0 := h0) h (u := u.val) (v := v.val) u.property v.property he x 0

def Solves (b : Box) (L h0 e : ℝ) (u : Cb) :=
  mapsBox b u ∧ ∀ x, step L h0 e u x = u x

theorem unique_solution (h : Certificate L) (he : |e| = 1) (hb : Bounds b h0) :
    ∃! u : Cb, Solves b L h0 e u := by
  letI : CompleteSpace (admissible b) := (closed_admissible b).completeSpace_coe
  let v : admissible b := ⟨BoundedContinuousFunction.const ℝ (b.lo:ℂ),
    fun _ => by simp only [BoundedContinuousFunction.const_apply,ofReal_re,ofReal_im,abs_zero]
                exact ⟨le_rfl,b.ordered,b.wide⟩⟩
  have hc := contracting h he hb
  obtain ⟨u,hu,_⟩ := hc.exists_fixedPoint v (edist_ne_top _ _)
  refine ⟨u.val,⟨u.property,fun x => ?_⟩,?_⟩
  · exact congrArg (fun w : admissible b => w.val x) hu.eq
  · rintro w ⟨hw,hf⟩
    have hw' : Function.IsFixedPt (iteration h he hb) ⟨w,hw⟩ :=
      Subtype.ext (BoundedContinuousFunction.ext hf)
    exact congrArg Subtype.val (hc.fixedPoint_unique' hw' hu)

end TetrationEnergy.Single.Weld

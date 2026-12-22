import TetrationEnergy.Single.Height.Heights
import TetrationEnergy.Single.Height.Smooth
import TetrationEnergy.Single.Height.Join

/-! Derivatives of the real height extensions on compact subsets of (−2,∞).

Only finite smoothness, through the order under consideration, is needed
for the joined functions. On each closed cell the formula is analytic.
Unique differentiation there recovers the ambient jets at both endpoints. -/

set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single
open Set Filter Topology Welding

variable {L : ℝ} {T : ℕ → ℝ → ℝ} {t : ℝ → ℝ}

private theorem height_forward_smooth (L : ℝ) (ht : SmoothLimit T t (Icc (-1) 0)) (n : ℕ) :
    SmoothLimit (fun i x => (fun y : ℝ => Real.exp (L*y))^[n] (T i (x-n)))
      (fun x => (fun y : ℝ => Real.exp (L*y))^[n] (t (x-n))) (Icc ((n:ℝ)-1) n) := by
  let g (y : ℝ) := Real.exp (L*y)
  have hg : AnalyticOnNhd ℝ g univ := fun _ _ => by unfold g; fun_prop
  have hg' (m : ℕ) : AnalyticOnNhd ℝ g^[m] univ := by
    induction m with
    | zero => exact analyticOnNhd_id
    | succ m ih =>
      rw [Function.iterate_succ]
      exact ih.comp hg (mapsTo_univ _ _)
  have hu : AnalyticOnNhd ℝ (fun x : ℝ => x-n) (Icc ((n:ℝ)-1) n) :=
    fun _ _ => by fun_prop
  have hm : MapsTo (fun x : ℝ => x-n) (Icc ((n:ℝ)-1) n) (Icc (-1) 0) :=
    fun _ hx => ⟨by linarith only [hx.1],sub_nonpos.mpr hx.2⟩
  have hf := ht.comp (SmoothLimit.const hu) isCompact_Icc isCompact_Icc hm
    (Eventually.of_forall fun _ => hm)
  exact SmoothLimit.of_upTo fun j => ((SmoothLimit.const (hg' n)).upTo j).comp (hf.upTo j)
    isCompact_Icc (mapsTo_univ _ _) (Eventually.of_forall fun _ => mapsTo_univ _ _)

private theorem height_backward_smooth (hL : 0 < L) (hs : HeightSeed t)
    (hS : ∀ᶠ i in atTop, HeightSeed (T i)) (ht : SmoothLimit T t (Icc (-1) 0))
    {a : ℝ} (ha : -2 < a) :
    SmoothLimit (fun i x => Real.log (T i (x+1)) / L) (fun x => Real.log (t (x+1)) / L)
      (Icc a (-1)) := by
  have hg : AnalyticOnNhd ℝ (fun y => Real.log y / L) (Ioi (0:ℝ)) :=
    fun _ hy => (analyticAt_log hy).div analyticAt_const hL.ne'
  have hu : AnalyticOnNhd ℝ (fun x : ℝ => x+1) (Icc a (-1)) := fun _ _ => by fun_prop
  have hm : MapsTo (fun x : ℝ => x+1) (Icc a (-1)) (Ioc (-1) 0) :=
    fun _ hx => ⟨by linarith only [ha,hx.1],by linarith only [hx.2]⟩
  have hm' := hm.mono_right Ioc_subset_Icc_self
  have hf := ht.comp (SmoothLimit.const hu) isCompact_Icc isCompact_Icc hm'
    (Eventually.of_forall fun _ => hm')
  exact SmoothLimit.of_upTo fun j => ((SmoothLimit.const hg).upTo j).comp (hf.upTo j)
    isCompact_Icc (fun _ hx => hs.pos _ (hm hx)) (hS.mono fun _ h _ hx => h.pos _ (hm hx))

private theorem height_cell_jets {K : Set ℝ} {v : ℕ → ℝ → ℝ} {u : ℝ → ℝ}
    (hK : UniqueDiffOn ℝ K) (hsub : K ⊆ Ioi (-2)) (hs : SmoothLimit v u K)
    (he : EqOn (heightExtension L t) u K)
    (he' : ∀ᶠ i in atTop, EqOn (heightExtension L (T i)) (v i) K)
    (j : ℕ) (hu : ∀ x ∈ Ioi (-2:ℝ), ContDiffAt ℝ j (heightExtension L t) x)
    (hv : ∀ᶠ i in atTop, ∀ x ∈ Ioi (-2:ℝ), ContDiffAt ℝ j (heightExtension L (T i)) x) :
    TendstoUniformlyOn (fun i => iteratedDeriv j (heightExtension L (T i)))
      (iteratedDeriv j (heightExtension L t)) atTop K := by
  have h := iteratedDeriv_eqOn_of_contDiffAt he hK (fun x hx => hu x (hsub hx))
    (fun x hx => (hs.1 x hx).contDiffAt)
  apply ((hs.2.2 j).congr_right h.symm).congr
  filter_upwards [he',hv,hs.2.1] with i hi hi' hi''
  exact (iteratedDeriv_eqOn_of_contDiffAt hi hK (fun x hx => hi' x (hsub hx))
    (fun x hx => (hi'' x hx).contDiffAt)).symm

/-- Transfer convergence in every derivative on [−1,0] to the jth ambient
derivative on each compact subset above height −2. The hypotheses on the
joined functions include their regularity at the integer heights. -/
theorem height_jets_of_smooth (hL : 0 < L) (hs : HeightSeed t)
    (hS : ∀ᶠ i in atTop, HeightSeed (T i)) (ht : SmoothLimit T t (Icc (-1) 0)) (j : ℕ)
    (hu : ∀ x ∈ Ioi (-2:ℝ), ContDiffAt ℝ j (heightExtension L t) x)
    (hv : ∀ᶠ i in atTop, ∀ x ∈ Ioi (-2:ℝ), ContDiffAt ℝ j (heightExtension L (T i)) x)
    {K : Set ℝ} (hK : IsCompact K) (hsub : K ⊆ Ioi (-2)) :
    TendstoUniformlyOn (fun i => iteratedDeriv j (heightExtension L (T i)))
      (iteratedDeriv j (heightExtension L t)) atTop K := by
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  rcases K.eq_empty_or_nonempty with h | hn
  · simp [h]
  obtain ⟨m,hm,hmin⟩ := hK.exists_isMinOn hn continuous_id.continuousOn
  obtain ⟨M,hM⟩ := hK.bddAbove
  obtain ⟨a,ha,ha'⟩ := exists_between (lt_min (show -2 < m from hsub hm)
    (by norm_num : (-2:ℝ) < -1))
  obtain ⟨ham,ha₁⟩ := lt_min_iff.mp ha'
  have hl : Icc a (-1) ⊆ Ioc (-2:ℝ) (-1) := fun _ hx => ⟨ha.trans_le hx.1,hx.2⟩
  have hleft := height_cell_jets (uniqueDiffOn_Icc ha₁) (fun _ hx => (hl hx).1)
    (height_backward_smooth hL hs hS ht ha)
    (fun _ hx => heightExtension_backward L hs.neg_one hs.zero (hl hx))
    (hS.mono fun _ h _ hx => heightExtension_backward L h.neg_one h.zero (hl hx)) j hu hv
  have hright : ∀ᶠ i in atTop, ∀ n ∈ Finset.range (⌈M⌉₊+1), ∀ x ∈ Icc ((n:ℝ)-1) n,
      dist (iteratedDeriv j (heightExtension L t) x)
        (iteratedDeriv j (heightExtension L (T i)) x) < ε := by
    apply (eventually_all_finset _).mpr
    intro n _
    have hr : Icc ((n:ℝ)-1) n ⊆ Ioi (-2) :=
      fun _ hx => lt_of_lt_of_le (by linarith [Nat.cast_nonneg (α := ℝ) n]) hx.1
    exact Metric.tendstoUniformlyOn_iff.mp (height_cell_jets
      (uniqueDiffOn_Icc (sub_lt_self (n:ℝ) zero_lt_one)) hr (height_forward_smooth L ht n)
      (fun _ hx => heightExtension_forward L hs.neg_one hs.zero n hx)
      (hS.mono fun _ h _ hx => heightExtension_forward L h.neg_one h.zero n hx) j hu hv) ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hleft ε hε,hright] with i hi hi'
  intro x hx
  rcases le_total x (-1) with h | h
  · exact hi x ⟨ham.le.trans (hmin hx),h⟩
  · exact hi' ⌈x⌉₊ (Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.ceil_mono (hM hx))))
      x (height_cell h)

end TetrationEnergy.Single


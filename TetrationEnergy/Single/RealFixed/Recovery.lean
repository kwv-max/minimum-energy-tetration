import TetrationEnergy.Single.RealFixed.BackwardJets

/-! All competitors under one energy cap share the same estimates for speed, Abel coordinate, inverse and real heights. -/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.RealFixed
open Real Finset

open Set Filter Topology Welding Rate

variable {L E E' : ℝ} {H : ℝ → ℝ} {j : ℕ} {K : Set ℝ} {g : ℝ → ℝ}

structure Bounds (L : ℝ) (H : ℝ → ℝ) (j : ℕ) (K : Set ℝ) (g : ℝ → ℝ) (E : ℝ) : Prop where
  speed : ∀ x ∈ Icc (0:ℝ) 1, |iteratedDerivWithin j g (Icc 0 1) x -
    iteratedDerivWithin j H (Icc 0 1) x| ≤ E
  abel : ∀ x ∈ Icc (0:ℝ) 1, |iteratedDerivWithin j (recoveredAbel g) (Icc 0 1) x -
    iteratedDerivWithin j (recoveredAbel H) (Icc 0 1) x| ≤ E
  inverse : ∀ x ∈ Icc (-1:ℝ) 0, |iteratedDerivWithin j (recoveredInverse g) (Icc (-1) 0) x -
    iteratedDerivWithin j (recoveredInverse H) (Icc (-1) 0) x| ≤ E
  tower : ∀ x ∈ K, |iteratedDeriv j (recoveredTower L g) x -
    iteratedDeriv j (recoveredTower L H) x| ≤ E

theorem Bounds.mono (h : Bounds L H j K g E) (he : E ≤ E') :
    Bounds L H j K g E' :=
  ⟨fun _ hx => (h.speed _ hx).trans he,fun _ hx => (h.abel _ hx).trans he,
    fun _ hx => (h.inverse _ hx).trans he,fun _ hx => (h.tower _ hx).trans he⟩

variable {M : ℝ} (p : Param L)

private theorem germ_eq {f g : ℝ → ℝ} (he : EqOn f g (Ioi (-2))) {x : ℝ}
    (hx : x ∈ Ioi (-2:ℝ)) : f =ᶠ[𝓝 x] g :=
  (isOpen_Ioi.eventually_mem hx).mono fun _ hy => he hy

theorem Param.family_at {o : ℕ → ℕ} (ho : Tendsto o atTop atTop) (j : ℕ) (hs : K ⊆ Ioi (-2))
    (F : ℕ → ℝ → ℝ) (hf : ∀ n, WithinFactor L M (o n) (F n))
    (hRate : ∀ l : ℕ, UniformRate 1 (fun n => iteratedDerivWithin l (F n) (Icc 0 1))
      (iteratedDerivWithin l p.speed (Icc 0 1)) (Icc 0 1)) :
    ∃ C > (0:ℝ), ∀ᶠ n in atTop, Recovers L (o n+1) (F n) ∧
      Bounds L p.speed j K (F n) (C * decay 1 n) := by
  have hL := p.Lpos
  choose v hc he using fun n => contDiff_extension_Icc zero_lt_one
    ((hf n).1.1.contDiffOn (hf n).1.2.1)
  have hv : AllRates 1 v p.speed (Icc 0 1) := by
    have hr (j : ℕ) : ∀ᶠ n in atTop, ∀ x ∈ Icc (0:ℝ) 1, ContDiffAt ℝ j (v n) x :=
      (ho.eventually (eventually_ge_atTop j)).mono fun n hn _ _ => (hc n).contDiffAt.of_le (by exact_mod_cast hn)
    have hp := p.speed_analytic
    intro j
    refine ⟨zero_lt_one,hp,hr j,fun i _ => ?_⟩
    have hd := uniqueDiffOn_Icc (zero_lt_one : (0:ℝ) < 1)
    apply (hRate i).congr
      (fun _ hx => iteratedDerivWithin_eq_iteratedDeriv hd (hp _ hx).contDiffAt hx)
    filter_upwards [hr i] with n hn x hx
    exact (iteratedDerivWithin_congr (he n) hx).trans
      (iteratedDerivWithin_eq_iteratedDeriv hd (hn x hx) hx)
  obtain ⟨a,b,hw,hb⟩ := Recover.common_bounds
    (Eventually.of_forall fun n => (hc n).continuous.continuousOn)
    ((hv 0).uniform.tendsto (hv 0).pos) p.unit_pos
  have hw' := p.speed_analytic
  have hA := hv.abelAt hw hb ho hc (Recover.abel_analytic hw hw')
    (fun _ hx => Recover.abel_deriv_germ hw hw' hx)
  obtain ⟨A,hA,ha'⟩ := hA.within_congr (uniqueDiffOn_Icc zero_lt_one) (show EqOn (recoveredAbel p.speed) (recoveredAbel p.speed) (Icc 0 1) from fun _ _ => rfl)
    (Eventually.of_forall fun n => recoveredAbel_congr (he n).symm) j
  let t := fun n => finiteSeed (o n) (v n)
  have ht : ∀ᶠ n in atTop, FiniteFlow (o n) (v n) (t n) :=
    hb.mono fun n hn => finiteSeed_spec hn (hc n)
  have hu := flowSeed_spec hw hw'
  have hi := hv.inverseAt hw hb ho hu.analytic hu.same
    (ht.mono fun _ hn => hn.same) (ht.mono fun _ hn => hn.regular) hu.ode
    (ht.mono fun _ hn => hn.ode)
  have hei := hu.same
  have hei' : ∀ᶠ n in atTop, EqOn (t n) (recoveredInverse (F n)) (Icc (-1) 0) :=
    ht.mono fun n hn => hn.same.trans (recoveredInverse_congr (he n).symm)
  obtain ⟨B,hB,hi'⟩ := hi.within_congr (uniqueDiffOn_Icc (by norm_num : (-1:ℝ) < 0))
    hei hei' j
  have hseed := hu.seed hw
  have hseed' : ∀ᶠ n in atTop, HeightSeed (t n) :=
    (ht.and hb).mono fun _ hn => hn.1.seed hn.2
  have hlim := heightExtension_congr hL hseed hei
  have hsmooth : ∀ᶠ n in atTop, ∀ x ∈ Ioi (-2:ℝ),
      ContDiffAt ℝ j (heightExtension L (t n)) x := by
    filter_upwards [ht,hb,ho.eventually (eventually_ge_atTop j)] with n hn hn' hj x hx
    exact (hn.smooth hn' hL (hc n) (hf n).1 (he n) x hx).of_le
      (by exact_mod_cast hj.trans (Nat.le_succ (o n)))
  have hpos : ∀ y ∈ Icc (-1:ℝ) 0, 0 < deriv (flowSeed p.speed) y := by
    intro y hy
    rw [(hu.ode y hy).self_of_nhds]
    exact mul_pos (Recover.time_pos hw) (p.unit_pos _ (hu.maps hw hy))
  obtain ⟨D,hD,hh⟩ := p.all_heights hseed hseed' hi hpos
    (fun x hx => (hu.analytic_extension hw hL hw' p.germ x hx).contDiffAt) hsmooth
  obtain ⟨S,hS,hv'⟩ := hRate j
  refine ⟨S+A+B+D,by positivity,?_⟩
  filter_upwards [hb,hseed',hei',hv',ha',hi',hh] with n hn hsn hen hvn han hin hhn
  have bound {c : ℝ} (hle : c ≤ S+A+B+D) :
      c * decay 1 n ≤ (S+A+B+D) * decay 1 n :=
    mul_le_mul_of_nonneg_right hle (by unfold decay; positivity)
  have trial : Trial L (o n+1) (F n) := (trial_iff hL (Nat.succ_pos (o n))).mpr (hf n).1
  refine ⟨trial.recovers hL (Nat.succ_pos (o n)) ?_,fun _ hx => (hvn _ hx).trans (bound (by linarith)),
    fun _ hx => (han _ hx).trans (bound (by linarith)),
    fun _ hx => (hin _ hx).trans (bound (by linarith)),?_⟩
  · intro x hx
    rw [he n hx]
    exact hn.pos.trans_le (hn.lower _ hx)
  intro x hx
  have hnow := heightExtension_congr hL hsn hen
  simp only [recoveredTower,← (germ_eq hnow (hs hx)).iteratedDeriv_eq j,
    ← (germ_eq hlim (hs hx)).iteratedDeriv_eq j]
  exact (hhn _ (hs hx)).trans (bound (by linarith))

variable (hM : 0 ≤ M)
include hM

theorem Param.family_bound (j : ℕ) (hs : K ⊆ Ioi (-2))
    (F : ℕ → ℝ → ℝ) (hf : ∀ n, WithinFactor L M n (F n)) :
    ∃ C > (0:ℝ), ∀ᶠ n in atTop, Recovers L (n+1) (F n) ∧
      Bounds L p.speed j K (F n) (C * decay 1 n) :=
  p.family_at (o:=id) tendsto_id j hs F hf (p.speed_rate hM hf)

theorem Param.coordinate_bound (j : ℕ) (hs : K ⊆ Ioi (-2)) :
    ∃ C > (0:ℝ), ∀ᶠ k in atTop, ∀ g, Trial L k g →
      energyAt k g ≤ M * energyAt k (minimumAt L k) →
      Recovers L k g ∧ Bounds L p.speed j K g (C * (k:ℝ)^(-(1:ℝ))) := by
  let R := max M 1
  let Q := fun C n g => Recovers L (n+1) g ∧ Bounds L p.speed j K g (C * decay 1 n)
  have hm (n : ℕ) : WithinFactor L R n (minimumSequence L n) :=
    ⟨(minimumSequence_minimizes p.Lpos n).1,
      le_mul_of_one_le_left (energyAt_nonneg (n+1) _) (le_max_right _ _)⟩
  have mono {C B : ℝ} {n : ℕ} {g : ℝ → ℝ} (hle : C ≤ B) (hq : Q C n g) : Q B n g :=
    ⟨hq.1,hq.2.mono (mul_le_mul_of_nonneg_right hle (by unfold decay; positivity))⟩
  obtain ⟨C,hC,hb⟩ := uniform_of_sequences (WithinFactor L R) Q (minimumSequence L) hm mono
    (p.family_bound (hM.trans (le_max_left _ _)) j hs)
  refine ⟨C,hC,eventually_order ?_⟩
  filter_upwards [hb] with n hn g hg hg'
  have hnear : WithinFactor L R n g := ⟨(trial_iff p.Lpos (Nat.succ_pos n)).mp hg,
    hg'.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (energyAt_nonneg _ _))⟩
  simpa only [Q,decay,Nat.cast_add,Nat.cast_one] using hn g hnear

/-- A single threshold and constant for every derivative through J. -/
theorem Param.full_bound (J : ℕ) (hs : K ⊆ Ioi (-2)) :
    ∃ C > (0:ℝ), ∀ᶠ k in atTop, J < k ∧ ∀ g, Trial L k g →
      energyAt k g ≤ M * energyAt k (minimumAt L k) →
      Recovers L k g ∧ ∀ j ≤ J, Bounds L p.speed j K g (C * (k:ℝ)^(-(1:ℝ))) := by
  choose C hC hb using fun j => p.coordinate_bound hM j hs
  obtain ⟨D,hD⟩ := ((finite_Iic J).image C).bddAbove
  have hle {j : ℕ} (hj : j ≤ J) : C j ≤ D := hD (mem_image_of_mem _ hj)
  have hall := (eventually_all_finite (finite_Iic J)).mpr fun j _ => hb j
  refine ⟨D,(hC J).trans_le (hle le_rfl),?_⟩
  filter_upwards [eventually_gt_atTop J,hall] with k hk h'
  refine ⟨hk,fun g hg hg' => ⟨(h' J self_mem_Iic g hg hg').1,fun j hj => ?_⟩⟩
  exact (h' j hj g hg hg').2.mono (mul_le_mul_of_nonneg_right (hle hj) (by positivity))

end TetrationEnergy.Single.RealFixed

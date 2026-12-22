import TetrationEnergy.Single.General.InsideTower
import TetrationEnergy.Single.Kneser.TowerLaws

/-! # Kneser laws from the interior certificate alone

The real restriction of the holomorphic inverse is determined by the
base cell and the translation equation on the slit plane.
-/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single
open Set Filter Topology Complex Fixed Orbit
open scoped ComplexConjugate

variable {L : ℝ} {A F G : ℂ → ℂ} {z : ℂ}

theorem kneserAbel_spec_of_certificate (h : Certificate L) :
    IsKneserAbel L (kneserAbel L) :=
  Classical.epsilon_spec (exists_kneser_abel h)

theorem kneserTower_spec_of_certificate (h : Certificate L) :
    IsKneserTower L (kneserTower L) := by
  have q := kneserAbel_spec_of_certificate h
  exact ⟨fun _ hz => (Slit.tower_local_of_certificate q h hz).1.1,
    kneserAbel L,q.univalent h,Slit.tower_inverse_of_certificate q h⟩

theorem IsKneserTower.unique_of_certificate (p : IsKneserTower L F)
    (h : Certificate L) (q : IsKneserTower L G) : EqOn F G Slit.domain := by
  obtain ⟨B,hB,he⟩ := p.inverse
  obtain ⟨C,hC,hf⟩ := q.inverse
  obtain ⟨A,r⟩ := exists_kneser_abel h
  apply Slit.inverse_unique r h p.analytic q.analytic
  intro x hx
  rw [← hB.agrees h r hx,he hx,hB.unique h hC hx,hf hx]

theorem Slit.tower_real_of_certificate (q : IsKneserAbel L A) (h : Certificate L)
    {t : ℝ} (ht : -2 < t) :
    tower L A t = (heightExtension L (kneserInverse L) t : ℂ) := by
  let f (y : ℝ) := (tower L A y).re
  have hr (y : ℝ) (hy : -2 < y) : tower L A y = (f y : ℂ) := by
    have he := (tower_local_of_certificate q h (real_mem.mpr hy)).2.2
    rw [conj_ofReal] at he
    exact (conj_eq_iff_re.mp he.symm).symm
  have hb : EqOn f (kneserInverse L) (Icc (-1) 0) := by
    have hi := (kneser_spec_of_certificate h).bijective_of_certificate h
    intro y hy
    obtain ⟨x,hx,rfl⟩ := hi.surjOn hy
    rw [kneserInverse,hi.invOn_invFunOn.1 hx]
    exact congrArg re (tower_abel_of_certificate q h hx)
  have hs (y : ℝ) (hy : -2 < y) : f (y+1) = Real.exp (L*f y) := by
    apply ofReal_injective
    rw [← hr _ (by linarith : -2 < y+1),ofReal_add,ofReal_one,
      (tower_local_of_certificate q h (real_mem.mpr hy)).2.1,hr _ hy,ofReal_exp,ofReal_mul]
  exact (hr t ht).trans (congrArg ofReal (heightExtension_unique h.root.Lpos hb hs ht))

theorem kneserTower_real_of_certificate (h : Certificate L) {t : ℝ} (ht : -2 < t) :
    kneserTower L t = (heightExtension L (kneserInverse L) t : ℂ) :=
  Slit.tower_real_of_certificate (kneserAbel_spec_of_certificate h) h ht

theorem Slit.tower_lower_of_certificate (q : IsKneserAbel L A) (h : Certificate L) (B : ℝ) :
    Tendsto (tower L A) (comap Complex.im atBot ⊓ 𝓟 {z : ℂ | |z.re| ≤ B})
      (𝓝 (conj (P L))) := by
  let b := comap Complex.im atBot ⊓ 𝓟 {z : ℂ | |z.re| ≤ B}
  have hi : Tendsto Complex.im b atBot := tendsto_comap.mono_left inf_le_left
  have ht : Tendsto (conj : ℂ → ℂ) b
      (comap Complex.im atTop ⊓ 𝓟 {z : ℂ | |z.re| ≤ B}) := by
    refine tendsto_inf.mpr ⟨tendsto_comap_iff.mpr ?_,tendsto_principal.mpr ?_⟩
    · exact tendsto_neg_atBot_atTop.comp hi
    exact eventually_inf_principal.mpr (Eventually.of_forall fun _ hz => hz)
  apply (continuous_conj.continuousAt.tendsto.comp ((tower_upper q h B).comp ht)).congr'
  filter_upwards [hi.eventually (eventually_lt_atBot 0)] with z hz
  have he := (tower_local_of_certificate q h (show z ∈ domain from Or.inr hz.ne)).2.2
  exact (congrArg conj he).trans (conj_conj _)

theorem kneser_laws_of_certificate (h : Certificate L) : KneserLaws L := by
  have q := kneserAbel_spec_of_certificate h
  have ht := kneser_spec_of_certificate h
  have hn := ht.data_of_certificate h
  have hi {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) := Slit.tower_abel_of_certificate q h hx
  have he {z : ℂ} (hz : z ∈ Slit.domain) := Slit.tower_local_of_certificate q h hz
  refine ⟨hn,ht.bijective_of_certificate h,fun _ p => p.unique h ht,
    fun _ hx => hi hx,⟨?_,Slit.tower_zero q h⟩,fun _ hz => (he hz).2.1,
    fun _ hz => (he hz).1.2,fun _ hz => (he hz).2.2,
    fun _ p => p.unique_of_certificate h (kneserTower_spec_of_certificate h),
    fun B _ => ⟨Slit.tower_upper q h B,Slit.tower_lower_of_certificate q h B⟩⟩
  simpa only [hn.1,ofReal_neg,ofReal_one,ofReal_zero] using! hi (left_mem_Icc.mpr zero_le_one)

theorem kneser_height_analytic_of_certificate (h : Certificate L) :
    AnalyticOnNhd ℝ (heightExtension L (kneserInverse L)) (Ioi (-2)) := by
  intro t ht
  have ha := (kneserTower_spec_of_certificate h).analytic _ (Slit.real_mem.mpr ht)
  apply ha.re_ofReal.congr
  filter_upwards [isOpen_Ioi.eventually_mem ht] with y hy
  exact congrArg re (kneserTower_real_of_certificate h hy)

theorem kneser_height_solution_of_certificate (h : Certificate L) :
    HeightSolution L (heightExtension L (kneserInverse L)) := by
  have hk := kneser_spec_of_certificate h
  have hb := hk.bijective_of_certificate h
  have hm := hk.strictMono_of_certificate h
  have hi := hb.invOn_invFunOn
  have hx := hb.surjOn.mapsTo_invFunOn
  have hn := hk.data_of_certificate h
  apply HeightSeed.solution _ h.root.Lpos
  refine ⟨?_,?_,?_,?_⟩
  · have hs : Icc (-1:ℝ) 0 ⊆ Ioi (-2) := fun _ hy => lt_of_lt_of_le (by norm_num) hy.1
    exact ((kneser_height_analytic_of_certificate h).continuousOn.mono hs).congr
      (fun _ hy => (heightExtension_base L hy).symm)
  · intro x hx' y hy hxy
    exact (hm.lt_iff_lt (hx hx') (hx hy)).mp (by rw [hi.2 hx',hi.2 hy]; exact hxy)
  · simpa only [hn.1] using! hi.1 (left_mem_Icc.mpr zero_le_one)
  · simpa only [hn.2.1] using! hi.1 (right_mem_Icc.mpr zero_le_one)

end TetrationEnergy.Single

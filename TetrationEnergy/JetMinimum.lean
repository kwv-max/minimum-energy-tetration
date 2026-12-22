import TetrationEnergy.JetImage

/-! 실수 L² 튜플에서의 존재성. 크네저 함수나 전달 부등식을 쓰지 않는다. -/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Jets
open Set RealScale
variable {k : ℕ}

def energy (r : ℝ) (u : Space k) := ‖diag (weights k r) u‖ ^ 2

theorem energy_formula (u : Space k) {r : ℝ} (hr : 0 < r) :
    energy r u = scaledSum k (fun i => ‖entry k i u‖ / ((i+1).factorial : ℝ)) r := by
  rw [energy, PiLp.norm_sq_eq_of_L2, scaledSum, Finset.sum_range]
  apply Finset.sum_congr rfl
  intro i _
  have he : entry k i.val u = u i := by rw [entry, dif_pos i.isLt]; rfl
  rw [he]
  change ‖weights k r i • u i‖^2 = _
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (weights_pos hr i)]
  unfold weights
  ring

theorem jet_projection {L : ℝ} (hne : (Admissible k L).Nonempty)
    {r : ℝ} (hr : 0 < r) :
    ∃ u ∈ Admissible k L, ∀ v ∈ Admissible k L, energy r u ≤ energy r v := by
  let A := diag (weights k r) '' Admissible k L
  obtain ⟨_, ⟨u, hu, rfl⟩, he⟩ := exists_norm_eq_iInf_of_complete_convex
    (show A.Nonempty from hne.image _) (weighted_closed L hr).isComplete
    (weighted_convex L r) 0
  refine ⟨u,hu,fun v hv => ?_⟩
  have h := he.trans_le (ciInf_le
    (show BddBelow (range (fun w : A => ‖(0:Space k) - w.val‖)) from
      ⟨0, by rintro _ ⟨w,rfl⟩; exact norm_nonneg _⟩)
    (⟨_,v,hv,rfl⟩ : A))
  unfold energy
  exact pow_le_pow_left₀ (norm_nonneg _) (by simpa using h) _

def Fits (L r : ℝ) (u : Space k) :=
  0 < r ∧ u ∈ Admissible k L ∧ energy r u ≤ (Real.log k)^2

theorem jet_attainment {L : ℝ} (hk : 3 ≤ k) (hne : (Admissible k L).Nonempty) :
    ∃ (r : ℝ) (u : Space k), Fits L r u ∧ ∀ (s : ℝ) (v : Space k), Fits L s v → r ≤ s := by
  refine attain_scale (Admissible k L) energy hk (fun hr => jet_projection hne hr)
    (fun u hu => ?_) (fun _ _ _ _ => sq_nonneg _) (fun u {r s} hr hrs => ?_)
  · apply pow_pos
    apply norm_pos_iff.mpr
    intro h
    have he := undo (weights k 1) (fun i => (weights_pos zero_lt_one i).ne') u
    rw [h,map_zero] at he
    exact excludes_zero k L (he.symm ▸ hu)
  · rw [energy_formula u hr, energy_formula u (hr.trans_le hrs)]
    exact comparison k _ hr hrs

open Filter Topology

/-- 최소 스케일에서 허용되는 튜플은 하나뿐이다. -/
theorem unique_at_least {L r : ℝ} {u v : Space k} (hu : Fits L r u) (hv : Fits L r v)
    (hmin : ∀ (s : ℝ) (w : Space k), Fits L s w → r ≤ s) : u = v := by
  let A := diag (weights k r)
  let w := (1/2 : ℝ) • u + (1/2 : ℝ) • v
  have hw : w ∈ Admissible k L :=
    convex_admissible k L hu.2.1 hv.2.1 (by norm_num) (by norm_num) (by norm_num)
  by_contra hne
  have hne' : A u ≠ A v := by
    intro h
    have ha (i : Fin k) := (weights_pos hu.1 i).ne'
    apply hne
    rw [← undo _ ha u, ← undo _ ha v, h]
  have hlt : energy r w < (Real.log k)^2 := by
    have hu' : ‖A u‖^2 ≤ (Real.log k)^2 := hu.2.2
    have hv' : ‖A v‖^2 ≤ (Real.log k)^2 := hv.2.2
    have hpos := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne'))
    have hp := parallelogram_law_with_norm ℝ (A u) (A v)
    change ‖A w‖ ^ 2 < _
    dsimp only [w]
    rw [map_add,map_smul,map_smul,← smul_add,norm_smul,Real.norm_eq_abs,
      abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
    linarith
  let b := fun i => ‖entry k i w‖ / ((i+1).factorial : ℝ)
  have hr := hu.1
  have hc : ContinuousAt (scaledSum k b) r := by
    unfold scaledSum
    have h : r ≠ 0 := hr.ne'
    fun_prop
  rw [energy_formula w hr] at hlt
  have hx : ∀ᶠ s : ℝ in 𝓝[<] r, 0 < s ∧ scaledSum k b s < (Real.log k)^2 :=
    ((lt_mem_nhds hr).and (hc.eventually (gt_mem_nhds hlt))).filter_mono nhdsWithin_le_nhds
  obtain ⟨s, ⟨hs, hs'⟩, hslt⟩ := (hx.and self_mem_nhdsWithin).exists
  exact (not_le.mpr hslt) (hmin s w ⟨hs,hw, by rw [energy_formula w hs]; exact hs'.le⟩)

theorem unique_minimum {L : ℝ} (hk : 3 ≤ k) (hne : (Admissible k L).Nonempty) :
    ∃ (r : ℝ) (u : Space k), Fits L r u ∧
      (∀ (s : ℝ) (v : Space k), Fits L s v → r ≤ s) ∧
      ∀ v : Space k, Fits L r v → u = v := by
  obtain ⟨r,u,hu,hm⟩ := jet_attainment hk hne
  exact ⟨r,u,hu,hm,fun _ hv => unique_at_least hu hv hm⟩

end TetrationEnergy.Jets

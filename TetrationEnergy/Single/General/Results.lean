import TetrationEnergy.Single.General.CertificateInterval
import TetrationEnergy.Single.General.InsideLaws
import TetrationEnergy.Single.General.IndexCutoff
import TetrationEnergy.Single.General.UpperShift
import TetrationEnergy.Single.General.Resonance
import TetrationEnergy.Single.Problem

/-!
# Results for intervals of bases

The finite minimization problem is well posed for all a > 1.
The interval and spectral results below are independent of the
exterior chart construction. Neither the Fourier lower bound nor
its failure alone settles convergence of the minimizers.
-/

set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single
open Real Set Fixed

variable {L a : ℝ}

/-- The finite problem does not need complex fixed points. -/
theorem finite_minimum_of_base (ha : 1 < a) (k : ℕ) (hk : 0 < k) :
    Least (log a) k (minimumAt (log a) k) ∧
    ∃! p : Polynomial ℝ, p.natDegree ≤ 2*k-1 ∧
      Least (log a) k (fun x => p.eval x) ∧
      ∀ f, Least (log a) k f ↔ EqOn f (fun x => p.eval x) (Icc 0 1) :=
  ⟨minimumAt_least (log_pos ha) hk,least_polynomial (log_pos ha) hk⟩

theorem kneserTower_chain_of_certificate (h : Certificate L) {x : ℝ}
    (hx : x ∈ Icc (0:ℝ) 1) :
    deriv (kneserTower L) ↑(kneser L x) * Complex.ofReal (deriv (kneser L) x) = 1 := by
  have law := kneser_laws_of_certificate h
  have ht : -2 < kneser L x := lt_of_lt_of_le (by norm_num) (law.bijective.mapsTo hx).1
  have hc := ((kneserTower_spec_of_certificate h).analytic _ (Slit.real_mem.mpr ht)).differentiableAt
  have hd := ((kneser_spec_of_certificate h).analytic _ hx).differentiableAt
  have hu := (hc.hasDerivAt.comp_ofReal.scomp x hd.hasDerivAt).hasDerivWithinAt
      (s := Icc 0 1)
  have he : EqOn ((fun t : ℝ => kneserTower L t) ∘ kneser L) Complex.ofReal (Icc 0 1) :=
    law.inverse
  have hv := hu.congr he.symm (he hx).symm
  have hw := (hasDerivAt_id' x).ofReal_comp.hasDerivWithinAt (s := Icc 0 1)
  have hdx := uniqueDiffOn_Icc zero_lt_one x hx
  have hm := (hv.derivWithin hdx).symm.trans (hw.derivWithin hdx)
  simpa only [Complex.real_smul,Complex.ofReal_one,mul_comm] using hm

theorem kneserSpeed_tower_of_certificate (h : Certificate L) {x : ℝ}
    (hx : x ∈ Icc (0:ℝ) 1) :
    Complex.ofReal (kneserSpeed L x) =
      deriv (kneserTower L) ↑(kneser L x) / deriv (kneserTower L) (-1) := by
  have h₁ := kneserTower_chain_of_certificate h (left_mem_Icc.mpr zero_le_one)
  rw [(kneser_data_of_certificate h).1,Complex.ofReal_neg,Complex.ofReal_one] at h₁
  have h₂ := kneserTower_chain_of_certificate h hx
  rw [kneserSpeed,Complex.ofReal_div,div_eq_div_iff
    (right_ne_zero_of_mul (h₂.trans_ne one_ne_zero))
    (left_ne_zero_of_mul (h₁.trans_ne one_ne_zero)),mul_comm,h₁,h₂]

structure InteriorResults (L : ℝ) : Prop where
  abel : IsKneserReal L (kneser L)
  complex : IsKneserTower L (kneserTower L)
  laws : KneserLaws L
  analytic : AnalyticOnNhd ℝ (heightExtension L (kneserInverse L)) (Ioi (-2))
  height : HeightSolution L (heightExtension L (kneserInverse L))
  identification : ∀ x ∈ Icc (0:ℝ) 1, Complex.ofReal (kneserSpeed L x) =
    deriv (kneserTower L) ↑(kneser L x) / deriv (kneserTower L) (-1)

theorem interior_results (h : Certificate L) : InteriorResults L where
  abel := kneser_spec_of_certificate h
  complex := kneserTower_spec_of_certificate h
  laws := kneser_laws_of_certificate h
  analytic := kneser_height_analytic_of_certificate h
  height := kneser_height_solution_of_certificate h
  identification _ hx := kneserSpeed_tower_of_certificate h hx

theorem interior_interval (h₂ : 2 ≤ a) (he : a ≤ exp 1) : InteriorResults (log a) :=
  interior_results (certificate_log_interval h₂ he)

theorem sector_data (ha : exp (1 / exp 1) < a) (hu : a ≤ exp (π/2)) :
    Root (log a) (θ (log a)) ∧ 0 ≤ m (log a) ∧
    3 < ν (log a) ∧ 0 < u (log a) ∧ δ (log a) ∈ Ioo 0 π ∧ FourierBound (log a) := by
  obtain ⟨h, ht⟩ := (root_angle_log_iff ((exp_pos _).trans ha)).mpr ⟨ha,hu⟩
  have hn := nu_gt_three h ht
  exact ⟨h,h.m_nonneg_iff.mpr ((angle_le_half_pi_iff h).mp ht),hn,
    phase_horizontal_pos h,⟨(phase_vertical_pos_iff h).mpr (by linarith),phase_lt_pi h⟩,
    fourier_of_base ha hu⟩

/-- The original unweighted estimate is false on a whole ray of bases. -/
theorem fourier_obstruction :
    ∃ a₀ : ℝ, exp 15 < a₀ ∧ 2 < ν (log a₀) ∧ ∀ a ≥ a₀, ¬ FourierBound (log a) := by
  obtain ⟨r,hr,hbad⟩ := exists_no_fourier_lower_threshold
  obtain ⟨x,hx,hν⟩ := nu_bijective.surjOn (show r ∈ Ioi (0:ℝ) by
    exact lt_trans (by norm_num) hr)
  have hroot := root_supercritical hx
  have hx15 : 15 < x := by
    by_contra! h
    exact hbad _ hroot hν.le (fourier_of_index hroot (nu_fifteen_gt.le.trans
      (nu_strictAntiOn.antitoneOn hx (hroot.supercritical.trans_le h) h)))
  refine ⟨exp x,exp_lt_exp.mpr hx15,by rw [log_exp,hν]; exact hr,?_⟩
  intro a ha
  have hl := (le_log_iff_exp_le ((exp_pos x).trans_le ha)).mpr ha
  have hg := hroot.supercritical.trans_le hl
  exact hbad _ (root_supercritical hg) ((nu_strictAntiOn.antitoneOn hx hg hl).trans hν.le)

end TetrationEnergy.Single

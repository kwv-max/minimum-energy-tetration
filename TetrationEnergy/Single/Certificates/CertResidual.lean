import TetrationEnergy.Single.Certificates.CertPanels
import TetrationEnergy.Single.Certificates.CertTable

/-! The two residual certificates from §3. The finite mesh and the analytic
tail estimates are combined here, with no numerical hypotheses. -/

set_option autoImplicit false
namespace TetrationEnergy.Single.Fixed
open Real MeasureTheory Cert

theorem panelTwo : Panel (E (log 2) dataTwo) 0 16 0.00140875 := by
  obtain ⟨hl,hc⟩ := tilesTwo_shape
  have hu := list_panel fitTwo paramsTwo_ok momentsTwo
    (List.ne_nil_of_length_pos (show 0 < tilesTwo.length by omega))
    (show 0+tilesTwo.length ≤ 64 by omega) tilesTwo_checked
  norm_num [hl,hc,micro] at hu ⊢
  exact hu

theorem panelE : Panel (E 1 dataE) 0 16 0.0017785 := by
  obtain ⟨hl,hc⟩ := tilesE_shape
  have hu := list_panel fitE paramsE_ok momentsE
    (List.ne_nil_of_length_pos (show 0 < tilesE.length by omega))
    (show 0+tilesE.length ≤ 64 by omega) tilesE_checked
  norm_num [hl,hc,micro] at hu ⊢
  exact hu

theorem residual_sup_two (x : ℝ) :
    ‖E (log 2) dataTwo x‖ < 0.0005 ∧ ‖deriv (E (log 2) dataTwo) x‖ < 0.002 :=
  fitTwo.residual_sup panelTwo x

theorem residual_sup_e (x : ℝ) :
    ‖E 1 dataE x‖ < 0.0005 ∧ ‖deriv (E 1 dataE) x‖ < 0.002 :=
  fitE.residual_sup panelE x

theorem residual_mass_two :
    Integrable (E (log 2) dataTwo) ∧ (∫ x : ℝ, ‖E (log 2) dataTwo x‖) < 0.004 :=
  fitTwo.residual_mass panelTwo (by norm_num)

theorem residual_mass_e :
    Integrable (E 1 dataE) ∧ (∫ x : ℝ, ‖E 1 dataE x‖) < 0.004 :=
  fitE.residual_mass panelE (by norm_num)

end TetrationEnergy.Single.Fixed


import TetrationEnergy.Single.General.Monotone
import TetrationEnergy.Single.General.AngleRoot
import TetrationEnergy.Single.General.Index
import TetrationEnergy.Single.General.PhaseOrder

/-!
# The geometric certificate on the whole interval of bases

The principal angle is increasing in the logarithmic base. Monotonicity
of the coordinates, phase, radial exponent and curvature transports
the strict endpoint bounds to every intermediate base.
-/

set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Fixed
open Real

variable {A B L : ℝ}

private theorem root_order_bounds (ha : Root A (θ A)) (hb : Root B (θ B))
    (h₁ : 1 ≤ θ A) (hab : θ A ≤ θ B) (h₂ : θ B ≤ π/2) :
    m B ≤ m A ∧ Y B ≤ Y A ∧ (β B).re ≤ (β A).re ∧
      curvature (θ A) ≤ curvature (θ B) ∧ gmin B ≤ gmin A := by
  refine ⟨?_,?_,?_,curvature_mono ha.angle.1 hab h₂,gmin_anti ha.angle.1 hab h₂⟩
  · rw [ha.m_exp,hb.m_exp]
    exact m_anti ha.angle.1 hab h₂
  · rw [ha.Y_exp,hb.Y_exp]
    exact Y_anti h₁ hab h₂
  rw [beta_re,beta_re]
  exact sub_le_sub_left (div_le_div_of_nonneg_right hab two_pi_pos.le) _

/-- Between any two logarithmic bases satisfying the certificate, all
the intermediate bases satisfy the same strict bounds. -/
theorem Certificate.between (ha : Certificate A) (hb : Certificate B)
    (h₁ : A ≤ L) (h₂ : L ≤ B) : Certificate L := by
  have r := root_supercritical (ha.root.supercritical.trans_le h₁)
  have hlow := theta_strictMonoOn.monotoneOn ha.root.supercritical r.supercritical h₁
  have hupp := theta_strictMonoOn.monotoneOn r.supercritical hb.root.supercritical h₂
  have hhalf := hupp.trans hb.theta_mem.2.le
  have htheta := And.intro (ha.theta.1.trans_le hlow) (hupp.trans_lt hb.theta.2)
  have ht : 1 ≤ θ A := le_trans (by norm_num) ha.theta.1.le
  obtain ⟨hm₁,hY₁,hd₁,hc₁,hg₁⟩ := root_order_bounds ha.root r ht hlow hhalf
  obtain ⟨hm₂,hY₂,hd₂,hc₂,hg₂⟩ :=
    root_order_bounds r hb.root (ht.trans hlow) hupp hb.theta_mem.2.le
  obtain ⟨hl₁,hn₁,hu₁,hv₁⟩ := phase_order ha.root r hlow hhalf
  obtain ⟨hl₂,hn₂,hu₂,hv₂⟩ := phase_order r hb.root hupp hb.theta_mem.2.le
  have hell := And.intro (ha.ell.1.trans_le hl₁) (hl₂.trans_lt hb.ell.2)
  exact {
    root := r
    m_range := ⟨hb.m_range.1.trans_le hm₂,hm₁.trans_lt ha.m_range.2⟩
    Y_range := ⟨hb.Y_range.1.trans_le hY₂,hY₁.trans_lt ha.Y_range.2⟩
    theta := htheta
    ell := hell
    d := ⟨hb.d.1.trans_le hd₂,hd₁.trans_lt ha.d.2⟩
    norm := ⟨hb.norm.1.trans_le hn₂,hn₁.trans_lt ha.norm.2⟩
    horizontal := ⟨ha.horizontal.1.trans_le hu₁,hu₂.trans_lt hb.horizontal.2⟩
    vertical := ⟨ha.vertical.1.trans_le hv₁,hv₂.trans_lt hb.vertical.2⟩
    nu := hb.nu.trans_le (nu_strictAntiOn.antitoneOn r.supercritical hb.root.supercritical h₂)
    curvature_end := ⟨ha.curvature_end.1.trans_le hc₁,hc₂.trans_lt hb.curvature_end.2⟩
    min_range := ⟨hb.min_range.1.trans_le hg₂,hg₁.trans_lt ha.min_range.2⟩ }

/-- All logarithmic bases between log 2 and 1. -/
theorem certificate_interval (h2 : log 2 ≤ L) (he : L ≤ 1) : Certificate L :=
  two.between e h2 he

/-- All real bases between 2 and e, including both endpoints. -/
theorem certificate_log_interval {a : ℝ} (h2 : 2 ≤ a) (he : a ≤ exp 1) :
    Certificate (log a) := by
  have ha : 0 < a := lt_of_lt_of_le (by norm_num) h2
  exact certificate_interval (log_le_log (by norm_num) h2) ((log_le_iff_le_exp ha).mpr he)

end TetrationEnergy.Single.Fixed

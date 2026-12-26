/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.FirstProfileTrialScale
public import GsqgSingular.YoungStripTrial

@[expose] public section

/-!
# The exterior used by the chosen first lattice

For every trial use the cropped, unscaled younger scalar. The
analytic exterior map is selected before its argument and only
evaluated on the complete graph.
-/

noncomputable section
namespace GsqgSingular.FirstProfile

open Set Filter GraphLevel.ErrorMode FirstScale
open Horizontal
open Horizontal.Capped (Grid)
open Horizontal.KernelData (Hermitian)
open TrialUpdate (Domain packetRate)
open scoped Topology

variable {α e R κ f b c C : ℝ} {φ : ℝ → ℝ} {h : Band.Bump e φ}
  {p : ℕ} {d : PacketBudget.coefficientData} {u : ℝ → ℂ} {Z : Carrier.Coeff}

set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1800000

namespace Choice

variable (a : Choice α R (Scales.L b 0) κ h p d f u Z)
  (s : Band.Scales (α-1) R e) (hL : 2 ≤ Scales.L b 0)

abbrev GridAt : Grid := ⟨waveCount α (Scales.L b 0),a.count⟩

abbrev FieldAt := a.layer (a.scale s hL).W

abbrev Input (α b f c C : ℝ) (I : ℕ → ℝ) := Domain α b (width α (Scales.L b 0) f) c C I

def expense (α b c : ℝ) := Real.exp (-(7 * packetRate α c * Scales.L b 0))

def Exterior (I : ℕ → ℝ) (B : ℝ) (n : ℕ)
    (g : Input α b f c C I → a.FieldAt s hL → a.FieldAt s hL) : Prop :=
  let δ := width α (Scales.L b 0) f
  let r : Input α b f c C I → Path :=
    TrialYoung.initialData a.period.ha a.period.hb.le B n (1/16)
  let η := expense α b c
  let hT := (Scales.T_pos b).le
  (∀ x w, ‖w‖ ≤ 1/32 → AnalyticAt ℂ (g x) w ∧ ‖g x w‖ ≤ η) ∧
  (∀ x w v, ‖w‖ ≤ 1/32 → ‖v‖ ≤ 1/32 → ‖g x w - g x v‖ ≤ η * ‖w-v‖) ∧
  (∀ x, ∀ d > 0, ∀ᶠ x' in 𝓝 x, ∀ w, ‖w‖ ≤ 1/32 → ‖g x' w - g x w‖ < d) ∧
  (∀ x w, ‖w‖ ≤ 1/32 → ∀ t, Time.OddAt w t →
    YoungStrip.EvenAt (G := a.GridAt) (g x w) t) ∧
  (∀ x w, ‖w‖ ≤ 1/32 → Hermitian w → Hermitian (g x w) ∧
    Time.Trace hT w (g x w) (fun t => PeriodicYoung.potential α δ (r x t)) ∧
    Time.Trace hT w (project (g x w)) (fun t => PeriodicYoung.potential α δ (r x t)))

end Choice

theorem trial_exterior (ha : 1 < α) (hu : α < 2) (s : Band.Scales (α-1) R e)
    (h : Band.Bump e φ) (hc : 0 < c) (C : ℝ) :
    ∀ᶠ b : ℝ in atTop, ∀ {κ f : ℝ} {p : ℕ} {d : PacketBudget.coefficientData}
      {u : ℝ → ℂ} {Z : Carrier.Coeff} (a : Choice α R (Scales.L b 0) κ h p d f u Z)
      (hL : 2 ≤ Scales.L b 0) (I : ℕ → ℝ) (B : ℝ) (n : ℕ),
      ∃ g, a.Exterior (c := c) (C := C) s hL I B n g := by
  filter_upwards [YoungStrip.scaled ha hu hc (bottom_pos s h) s.pos s.thin
    (threshold α h) C 5] with b hg
  intro κ f p d u Z a hL I B n
  obtain ⟨_,_,_,_,H⟩ := hg f a.band
  exact H (a.scale s hL).W (fun _ => rfl) (fun _ => rfl)
    (a.scale s hL).rho_le (TrialUpdate.box b (width α (Scales.L b 0) f) I) B n

end GsqgSingular.FirstProfile

/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.FirstProfileResolve
public import GsqgSingular.FirstGraphScale
public import GsqgSingular.FirstProfileInput

@[expose] public section

/-!
# The ordinary first-strip size on the actual weighted clock
-/

noncomputable section
namespace GsqgSingular.FirstProfile

open Set Filter GraphLevel GraphLevel.ErrorMode FirstScale FrameChain
open Horizontal PacketBudget
open Horizontal.KernelData (Hermitian)
open Carrier.Lift (leadCost tailCost)
open TrialUpdate (packetRate packetRate_bounds)

variable {α e R κ L f b U c : ℝ} {φ : ℝ → ℝ} {h : Band.Bump e φ}
  {p : ℕ} {d : coefficientData} {u : ℝ → ℂ} {Z : Carrier.Coeff}

theorem source_small (ha : 1 < α) (hc : 0 < c) :
    ∀ᶠ b : ℝ in atTop,
      Real.exp (-(7 * packetRate α c * Scales.L b 0)) ≤ FirstStretch.freq (Scales.L b 0) := by
  have hr := (packetRate_bounds (zero_lt_one.trans ha) hc).1
  have hL : Tendsto (fun b => Scales.L b 0) atTop atTop := by
    simpa only [Scales.L_zero] using Real.tendsto_exp_atTop
  filter_upwards [hL.eventually (power_exp_small 1 0 (-78)
    (by positivity : 0 < 7 * packetRate α c) zero_lt_one)] with b hb
  simpa only [Real.rpow_zero,one_mul,neg_mul,first_freq (Scales.L_pos b 0)] using hb

set_option synthInstance.maxHeartbeats 180000
set_option maxHeartbeats 1800000

namespace Choice

variable (a : Choice α R L κ h p d f u Z)
  (s : Band.Scales (α-1) R e) (hL : 2 ≤ L)

def scale : FirstGraph.Scale := FirstGraph.Scale.first α hL (a.pos s)


theorem response_exists : Nonempty (a.torus (a.scale s hL).W s) :=
  response s h a.period a.count (a.scale s hL).W (fun _ => le_rfl)

theorem scale_radius (hhi : threshold α h ≤ U) (t) : (a.scale s hL).W.ρ t ≤ U :=
  ((a.scale s hL).rho_le t).trans
    ((div_le_self (a.pos s).le (by norm_num : (1:ℝ) ≤ 16)).trans
      (a.band.2.trans hhi))

theorem ordinary (hU : 1 ≤ U) (hhi : threshold α h ≤ U)
    (hp : 1 ≤ p) (hd : ∀ i, ∀ j ∈ Carrier.pairs p, 0 ≤ d i j)
    (hs : sizePrice U d * FirstStretch.freq L ≤ 1/32)
    (ht : tailCost U U p d 5 + (1+U)^5 ≤ L)
    (z : a.layer (a.scale s hL).W)
    (hz : ‖z‖ ≤ (a.scale s hL).lowerCost 5 * L^(-ballPower α 5))
    (hr : Hermitian z) :
    ‖a.primary (a.scale s hL).W + z‖ ≤ 1/32 ∧
    Hermitian (a.primary (a.scale s hL).W + z) := by
  let W := (a.scale s hL).W
  let hν := Carrier.Lift.first _ a.count
  let w := a.primary W
  let v : a.layer W := Carrier.Lift.wave W hν 5 a.carrier.regular (carrierAmplitude L f) 1
  have hf := a.pos s
  have hh := a.band.2.trans hhi
  have hl := one_le_two.trans hL
  have hpos := zero_lt_one.trans_le hl
  have ha (t) : |carrierAmplitude L f t| ≤ L^(-78:ℝ) :=
    (amplitude_bound hpos hf t).trans_eq (first_freq hpos).symm
  have H := Carrier.Lift.strip_at_scale hν 5 a.carrier a.region a.resolves hp hd a.entries
    (W := W) (fun _ => hh) (zero_le_one.trans hU) (a.scale_radius s hL hhi)
    hl (fun _ => rfl) ha
  have hv : ‖v‖ ≤ leadCost U U 5 d * FirstStretch.freq L :=
    H.1.trans_eq (by rw [first_freq hpos])
  have hw : ‖w-v‖ ≤ tailCost U U p d 5 * L^2 * FirstStretch.freq L ^ 2 :=
    H.2.1.trans_eq (by rw [first_freq hpos])
  have he := pair_error hpos ht hw (hz.trans (correction_size hl hf hh α 5))
  have hb := sizePrice_ge U d
  have hg : ‖(0 : a.layer W)‖ ≤ sizePrice U d * FirstStretch.freq L :=
    by rw [norm_zero]; exact mul_nonneg (zero_le_one.trans hb) (freq_pos hpos).le
  refine ⟨(strip_error hl hb (add_le_add_left (le_abs_self _) 1) hv hg he).1.trans hs,?_⟩
  exact Time.hermitian_add (Carrier.Lift.solution_hermitian W hν 5
    (carrierAmplitude L f) a.carrier a.region a.resolves a.mode p) hr

end Choice
end GsqgSingular.FirstProfile

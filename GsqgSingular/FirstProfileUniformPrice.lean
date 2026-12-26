/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.FirstProfileSeeds
public import GsqgSingular.GraphLevelBoundedStep

@[expose] public section

/-!
# Uniform initial jets before choosing the first scale

The carrier price and the correction price each contain a negative
power of the scale. Removing these powers bounds every fixed initial
jet at once, with an order-dependent constant independent of the
scale and the trial.
-/

noncomputable section
namespace GsqgSingular.FirstProfile

open Set Filter FrameChain PacketBudget Scales GraphLevel
open Carrier.Lift (startCost)

variable {α e R κ f b c C U M B δ γ L : ℝ} {φ : ℝ → ℝ} {h : Band.Bump e φ}
  {p n : ℕ} {d : coefficientData} {u : ℝ → ℂ} {Z : Carrier.Coeff} {v : WaveBounds}
  {I J K J' : ℕ → ℝ}

def traceCap (U : ℝ) (p : ℕ) (d : coefficientData) (K : ℕ → ℝ) :=
  tracePrice U (startCost U p d) K

theorem traceCap_le (hL : 1 ≤ L) (hf : 0 < f) (hh : f ≤ U) (α : ℝ) (m p : ℕ)
    (d : coefficientData) (K : ℕ → ℝ) (i : ℕ) :
    selectedTrace α f U L m p d K i ≤ traceCap U p d K i := by
  have hp := zero_lt_one.trans_le hL
  have he (a b : ℝ) (hb : 0 ≤ b) : |a * L^(-b)| ≤ |a| := by
    rw [abs_mul,abs_of_pos (Real.rpow_pos_of_pos hp _)]
    exact mul_le_of_le_one_right (abs_nonneg _)
      (Real.rpow_le_one_of_one_le_of_nonpos hL (neg_nonpos.mpr hb))
  unfold selectedTrace traceCap tracePrice carrierTrace correctionTrace
  exact mul_le_mul
    (pow_le_pow_left₀ (by positivity) (by linarith only [hh]) _)
    (add_le_add (he _ 78 (by norm_num)) (he _ (ballPower α m) (by linarith only [ballPower_ge α m])))
    (by positivity) (by have := hf.trans_le hh; positivity)

theorem Assignment.start_replace {X : Type*} [TopologicalSpace X] {a g : X → Path}
    (hδ : 0 < δ) (hd : δ ≤ 1) (H : Assignment α b δ f γ M v J a g)
    (hJ : ∀ i, 0 ≤ J' i)
    (hb : ∀ i j x, δ^j * ‖iteratedFDeriv ℝ j (g i 0) x‖ ≤ J' j) :
    Assignment α b δ f γ M v J' a g := by
  have hs (i : X) : State α b δ f γ M v J' (a i) (g i) := by
    have h := H.state i
    exact ⟨h.joint,h.regular,h.even,h.range,h.plateau,h.outside,h.rough,
      h.true_velocity,h.fifth,hb i,h.drift,h.first⟩
  have h₀ : (0:ℝ) ∈ Icc 0 (T b) := left_mem_Icc.mpr (T_pos b).le
  refine ⟨hs,⟨?_,H.ready.2⟩,H.continuous⟩
  intro i
  exact box_mem hδ hd hJ (snapshot hs i) ((hs i).range 0 h₀) ((hs i).even 0 h₀)
    ((hs i).plateau 0 h₀ 0 (by change |(0:ℝ)| ≤ _; rw [abs_zero]; positivity)) (hb i)


def StartControl (e : ℝ) (φ : ℝ → ℝ) (D J : ℕ → ℝ) : Prop :=
  ∀ {S P δ f : ℝ} {Y : Event → ℝ} (hP : 0 < P),
    5/2 < P → 0 < δ → 0 < S →
    Admissible e (Icc (-S) 0) (signedDensity φ) Y → AtStart e S f D Y →
    ∀ j : ℕ, ∀ z, δ^j *
      ‖iteratedFDeriv ℝ j (scalar hP S f δ (signedDensity φ) Y 0) z‖ ≤ J j

theorem start_control (s : Band.Scales (α-1) R e) (h : Band.Bump e φ) (hU : 0 < U)
    (p : ℕ) (d : coefficientData) (K : ℕ → ℝ) :
    ∃ J : ℕ → ℝ, (∀ i, 0 ≤ J i) ∧ StartControl e φ (traceCap U p d K) J := by
  obtain ⟨J,hJ,h₀⟩ := uniform_start s.pos s.thin h
    (tracePrice_nn hU (startCost U p d) K)
  refine ⟨J,hJ,?_⟩
  intro S P δ f Y hP hw hδ hT A H
  exact (h₀ hP hw hδ hT A H).2

set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1800000

theorem Choice.Produced.controlled {a : Choice α R (Scales.L b 0) κ h p d f u Z}
    {s : Band.Scales (α-1) R e}
    (H : a.Produced s c C U M v K J I B n)
    (hL : 1 ≤ Scales.L b 0) (hh : threshold α h ≤ U)
    (hJ : ∀ i, 0 ≤ J' i) (hs : StartControl e φ (traceCap U p d K) J') :
    a.Produced s c C U M v K J' I B n := by
  obtain ⟨g,Q,Y,hY,hg⟩ := H
  refine ⟨g,Q.start_replace a.period.hd a.small hJ ?_,Y,hY,hg⟩
  intro x
  have hw := period_large a.period.hd a.small a.period.hs
  obtain ⟨he,_,_,G,_,_⟩ := hg x
  rw [he]
  refine hs (f := f) a.period.pos hw a.period.hd (T_pos b) G.admissible ?_
  exact fun i => (G.start i).enlarge
    (traceCap_le hL (a.pos s) (a.band.2.trans hh) α 5 p d K i)

end GsqgSingular.FirstProfile

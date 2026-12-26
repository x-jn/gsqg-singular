/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.FirstGraphData
public import GsqgSingular.GraphLevelResponseNorm

@[expose] public section

/-!
# Fifth order accuracy and the spatial derivatives of the time derivative

Only the scalar thresholds change when passing from the norm of
coefficients to the spatial norm. The constants are fixed before
choosing the exterior data.
-/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1200000
open Set MeasureTheory
open scoped ENNReal
namespace GsqgSingular.FirstGraph
open Horizontal Horizontal.VerticalJet Propagator WeightedStep GraphLevel GraphLevel.ErrorMode
open Horizontal.Capped (Grid)

open FirstProfile FirstScale Filter
open PacketBudget (coefficientData)
open Carrier.Lift (tailCost)
open scoped Topology

variable {α ε R κ f b c C U : ℝ} {φ : ℝ → ℝ} {h : Band.Bump ε φ}
    {q : ℕ} {d : coefficientData} {u : ℝ → ℂ} {Z : Carrier.Coeff}
    (a : Choice α R (Scales.L b 0) κ h q d f u Z)
    (σ : Band.Scales (α-1) R ε) (hL : 2 ≤ Scales.L b 0)
    {I : ℕ → ℝ} {B : ℝ} {n : ℕ}
    {g : Choice.Input α b f c C I → a.FieldAt σ hL → a.FieldAt σ hL}
    {z : Choice.Input α b f c C I → a.FieldAt σ hL}

set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000

def firstTerm (L f : ℝ) (u : ℝ → ℂ) (s : ℝ) (z : Point) :=
  FirstStretch.waveAt L f (s+FirstStretch.time L) * GraphKernel.firstWave u (f*z.1,z.2)

def Accuracy (ε L f A : ℝ) (u : ℝ → ℂ) (V : Event → ℝ) : Prop :=
  ∀ s ∈ Icc (-(FirstStretch.time L)) 0,
    Estimates.Bounded (Estimates.domain ε) 5 (noise L)
      (Estimates.rescale V s f - firstTerm L f u s) ∧
    Estimates.Bounded (Estimates.domain ε) 4 (2^4 * (A * FirstStretch.freq L))
      (Estimates.rescale (Time.timeDerivative (FirstStretch.time L) V) s f)

theorem accurate {L A ε f R : ℝ} {u : ℝ → ℂ} {N : ℕ} {hN : 0 < N}
    {W : Weights (Time.J (FirstStretch.time L))}
    {D : Family ε 5} (F : D.TorusResponse W (Mixed.first N hN))
    (hT : 0 < FirstStretch.time L) (hw : ∀ t, W.w t = 1) (hω : ∀ t, W.ω t = f)
    {a v g : KernelData.Strip W (Mixed.first N hN) ε 5}
    (ha : ‖a‖ ≤ R * FirstStretch.freq L) (hg : ‖g‖ ≤ R * FirstStretch.freq L)
    (hs : R * FirstStretch.freq L ≤ 1/32)
    (hf : F.Driven hT.le (by decide : 4+1 ≤ 5) a g)
    (hl : Leading hT.le f u v) (hq : 2^5 * ‖a-v‖ ≤ noise L)
    (he : priceAt D.toKernelData R = A) :
    Accuracy ε L f A u (restored hT.le a) := by
  subst A
  intro s h
  constructor
  · have hd := Time.shifted_sub hT.le D.small D.upper hω (fun t => (hw t).le) a v h
    refine (hd.enlarge hq).congr ?_
    intro y hy
    simp only [Pi.sub_apply]
    exact congrArg (_ - ·) (hl (s+FirstStretch.time L) (Time.shift_mem h) (f*y.1) y.2 hy.2).symm
  · have hh := driver_size F (by decide : 4+1 ≤ 5) hs ha hg
    unfold Family.TorusResponse.Driven at hf
    exact Time.Follows.uniform_time_bound hT D.small D.upper hf hω
      (fun t => by rw [hw,one_mul]; exact hh) s h

open Carrier.Lift (leadCost)

theorem packet_accuracy {L : ℝ} {E : Type*} [NormedAddCommGroup E]
    {w z v : E} {A B : ℝ} (hl : 0 < L)
    (ht : 2^5 * (A+B) ≤ L)
    (hw : ‖w-v‖ ≤ A * L^2 * FirstStretch.freq L ^ 2)
    (hz : ‖z‖ ≤ B * L^2 * FirstStretch.freq L ^ 2) :
    2^5 * ‖w+z-v‖ ≤ noise L := by
  rw [add_sub_right_comm]
  refine (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add hw hz))
    (by norm_num : (0:ℝ) ≤ 2^5)).trans ?_
  refine le_trans (le_of_eq ?_) (carrier_small hl ht)
  ring

variable {K : ℕ → ℝ} {F : a.torus (a.scale σ hL).W σ}
    (hU : 1 ≤ U) (hu : threshold α h ≤ U)
    (hp : 1 ≤ q) (hd : ∀ i, ∀ j ∈ Carrier.pairs q, 0 ≤ d i j)
    (hs : sizePrice U d * FirstStretch.freq (Scales.L b 0) ≤ 1/32)
    (ht : tailCost U U q d 5 + (1+U)^5 ≤ Scales.L b 0)
    (ht' : 2^5 * (tailCost U U q d 5 + (1+U)^5) ≤ Scales.L b 0)
    (hμ : Choice.expense α b c ≤ FirstStretch.freq (Scales.L b 0))
    (hg : a.Exterior σ hL I B n g) (hz : a.Correction σ hL F K g z)

include hU hu hp hd hs ht hμ hg hz

set_option maxHeartbeats 4000000 in
include ht' in
theorem actual :
    let L := Scales.L b 0
    let δ := width α L f
    let A := priceAt (plane a.period.ha a.period.hb σ h) (sizePrice U d)
    let V := (a.scale σ hL).W
    let w := a.primary V
    let r : Choice.Input α b f c C I → Path :=
      TrialYoung.initialData a.period.ha a.period.hb.le B n (1/16)
    ∀ x,
      let Y := restored (Scales.T_pos b).le (w+z x)
      GraphData α L (height α L f) δ f ε A (2^5) (waveCount α L)
        (selectedTrace α f U L 5 q d K) φ u (r x) Y ∧
      Accuracy ε L f A u Y := by
  intro L δ A V w r x Y
  let hν := Carrier.Lift.first _ a.count
  let v : a.layer V := Carrier.Lift.wave V hν 5 a.carrier.regular (carrierAmplitude L f) 1
  let gh := g x (w+z x)
  have hf := a.pos σ
  have hh := a.band.2.trans hu
  have hl := one_le_two.trans hL
  have hpos := zero_lt_one.trans_le hl
  have hT := Scales.T_pos b
  obtain ⟨_,hn,hreal,hodd,hjets,hflow⟩ := hz
  have hfull := a.ordinary σ hL hU hu hp hd hs ht (z x) (hn x) (hreal x)
  have hvg : ‖gh‖ ≤ sizePrice U d * FirstStretch.freq L :=
    (hg.1 x _ hfull.1).2.trans (hμ.trans
      (le_mul_of_one_le_left (FirstProfile.freq_pos hpos).le (sizePrice_ge U d)))
  constructor
  · have htr := (hg.2.2.2.2 x _ hfull.1 hfull.2).2.1
    exact of_selected F hl hT h (by decide) rfl rfl rfl (fun _ => rfl) (fun _ => rfl)
      (period_identity α _ hf) a.carrier a.region a.resolves a.mode hp hd a.entries
      hf hh hU (a.scale_radius σ hL hu) (sizePrice_ge U d)
      (add_le_add_left (le_abs_self _) 1) ht hs le_rfl (hn := (by decide : 4+1 ≤ 5))
      (z := z x) (g := gh) (hn x) hvg (hreal x) (hodd x) (hjets x) htr (hflow x)
  · have H := Carrier.Lift.strip_at_scale hν 5 a.carrier a.region a.resolves hp hd a.entries
      (W := V) (fun _ => hh) (zero_le_one.trans hU) (a.scale_radius σ hL hu)
      hl (fun _ => rfl) (amplitude_scale _ hf hpos)
    have hv : ‖v‖ ≤ leadCost U U 5 d * FirstStretch.freq L :=
      H.1.trans_eq (by rw [first_freq hpos])
    have hw : ‖w-v‖ ≤ tailCost U U q d 5 * L^2 * FirstStretch.freq L ^ 2 :=
      H.2.1.trans_eq (by rw [first_freq hpos])
    have hcorr := (hn x).trans (correction_size hl hf hh α 5)
    have he := pair_error hpos ht hw hcorr
    have hsize := (strip_error hl (sizePrice_ge U d)
      (add_le_add_left (le_abs_self _) 1) hv hvg he).1
    have h₁ := Carrier.Lift.follows hν (by decide : 4+1 ≤ 5) F.plane a.carrier a.region
      (amplitude_growth_real hpos hT.le f) (fun _ => rfl)
    exact accurate F hT (fun _ => rfl) (fun _ => rfl) hsize hvg hs
      (F.driven_of_correction h₁ (hflow x))
      (carrier_lead hT.le V 5 _ a.count a.carrier)
      (packet_accuracy hpos ht' hw hcorr) rfl

end GsqgSingular.FirstGraph

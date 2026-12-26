/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.FirstGraphPhysical

@[expose] public section

/-!
# Real physical graph families and their initial data

The observations involve the actual columns and a cell integral.
No arbitrary choices of Fourier representatives appear in the statement.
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
open scoped Real Topology

variable {α ε R κ f b c C U : ℝ} {φ : ℝ → ℝ} {h : Band.Bump ε φ}
    {q : ℕ} {d : coefficientData} {u : ℝ → ℂ} {Z : Carrier.Coeff}
    {a : Choice α R (Scales.L b 0) κ h q d f u Z}
    {σ : Band.Scales (α-1) R ε} {hL : 2 ≤ Scales.L b 0}
    {K I : ℕ → ℝ} {B : ℝ} {n : ℕ}

set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 200000

def Column (ε S : ℝ) (N : ℕ) (Y : Event → ℝ) : Prop :=
  ∀ y ∈ bands ε,
    (∀ s ∈ Icc (-S) 0,
      (∫ x in Icc (-(2*π*N/2)) (2*π*N/2), Y ((s,x),y)) = 0) ∧
    ∃ f : ℂ → ℂ, Differentiable ℂ f ∧ ∀ x : ℝ, (f x).re = Y ((-S,x),y)

theorem Scale.column (p : Scale) {G : Grid} {M : ℕ} {v : p.Layer G ε M}
    (hv : p.BandLimited q v) :
    Column ε p.T G.N (restored p.duration.le v) := by
  intro y hy
  let z : domain ε := ⟨y,bands_eq_domain ε ▸ hy⟩
  constructor
  · intro s hs
    exact p.column_mean hv.1 ⟨s+p.T,Time.shift_mem hs⟩ z
  obtain ⟨f,hf,he⟩ := p.column_entire hv z
  refine ⟨f,hf,fun x => ?_⟩
  simpa only [restored,Time.shifted,Function.comp_apply,Time.event,neg_add_cancel] using he x

def ClassicalFamily (ha : 1 < α) (hu : α < 2)
    (ε b f A c C : ℝ) (φ : ℝ → ℝ) (u : ℝ → ℂ) (H I : ℕ → ℝ)
    (B : ℝ) (n : ℕ) (Y : Choice.Input α b f c C I → Event → ℝ) : Prop :=
  let L := Scales.L b 0
  let δ := width α L f
  let P := height α L f
  let T := Scales.T b
  let N := waveCount α L
  let r : Choice.Input α b f c C I → Path := TrialYoung.initialData ha hu.le B n (1/16)
  UniformGraph ε T Y ∧ ∀ x,
    GraphData α L P δ f ε A (2^5) N H φ u (r x) (Y x) ∧
    Accuracy ε L f A u (Y x) ∧
    Column ε T N (Y x) ∧
    (∀ η > 0, ∀ᶠ y in 𝓝 x, ∀ s ∈ Icc (-T) 0,
      Estimates.Bounded (Estimates.domain ε) 5 η
        (Estimates.rescale (Y y) s f - Estimates.rescale (Y x) s f)) ∧
    ∀ m : ℕ, ∀ η > 0, ∀ᶠ y in 𝓝 x,
      Estimates.Bounded (Estimates.domain ε) m η
        (Estimates.rescale (Y y) (-T) f - Estimates.rescale (Y x) (-T) f)

theorem Realized.family (H : Realized a σ hL U c C K I B n) :
    ∃ Y, ClassicalFamily a.period.ha a.period.hb ε b f
      (priceAt (plane a.period.ha a.period.hb σ h) (sizePrice U d)) c C φ u
      (selectedTrace α f U (Scales.L b 0) 5 q d K) I B n Y := by
  let p := a.scale σ hL
  let w := a.primary p.W
  obtain ⟨_,_,z,_,hz,hi,_,hout⟩ := H
  refine ⟨fun x => restored (Scales.T_pos b).le (w+z x),?_,?_⟩
  · exact Time.uniform_graph (Scales.T_pos b).le (u := fun x => w+z x)
      (continuous_const.add hz.1)
  intro x
  obtain ⟨hd,he,_,hb,hc⟩ := hout x
  exact ⟨hd,he,p.column hb,hc,fun m => hi m x⟩

end GsqgSingular.FirstGraph

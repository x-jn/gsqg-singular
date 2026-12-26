/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.FirstProfileAllTime
public import GsqgSingular.FirstProfileUniform
public import GsqgSingular.PeriodicYoungVelocity

@[expose] public section

/-!
# Physical transport with the actual younger source

The rough source is used only on a single cell. At times when it
agrees there almost everywhere with a smooth periodic scalar, the
transport law automatically uses the true Fourier velocity of that
scalar. The periodic extension chosen for persistence disappears.
-/

noncomputable section
namespace GsqgSingular.FirstProfile

open Set MeasureTheory GraphLevel FirstScale
open Synthesis (rotatedGradient)
open scoped Real ContDiff

variable {T P δ e α f t B : ℝ} {Z : Event → ℝ} {φ p : ℝ → ℝ} {a : Path}

/-- Sufficient hypotheses on a young source for regularity of the
physical scalar. The analytic graph construction has extra hypotheses. -/
structure OnCell (T δ : ℝ) (a : Path) : Prop where
  integrable : ∀ t ∈ Icc 0 T, IntegrableOn (a t) cell
  support : ∀ t ∈ Icc 0 T, ∀ q ∈ cell, a t q ≠ 0 → |q.2| ≤ δ/8
  mass : ∃ M : ℝ, ∀ t ∈ Icc 0 T, (∫ q in cell, ‖a t q‖) ≤ M

def Equation (α T P δ e f : ℝ) (p : ℝ → ℝ) (Z : Event → ℝ) (a : Path) (t : ℝ) :=
  GraphEquation (Icc (-T) 0) e (onPeriod P (periodicKernel α δ)) p
    (fun _ => f) Z (t-T) 1 0 (PeriodicYoung.potential α δ (a t))

def Advected (α T δ : ℝ) (g : Path) (t : ℝ) (v : Point → Point) :=
  ∀ x, HasDerivWithinAt (fun r => g r x)
    (-(fderiv ℝ (g t) x (Synthesis.velocity α (δ^α • g t) x + v x))) (Icc 0 T) t

theorem physical_prefix (ha : 1 < α) (hu : α < 2)
    (hP : 0 < P) (hw : 5/2 < P) (hδ : 0 < δ) (hd : δ ≤ 1) (hs : δ * P = 2*π)
    (hT : 0 < T) (hf : 0 < f)
    (A : Admissible e (Icc (-T) 0) p Z) (hn : Normalized e p)
    {N : ℕ} (hN : f*P = 2*π*N)
    (hper : ∀ y ∈ bands e, Function.Periodic (fun x => Z ((t-T,x),y)) (2*π*N))
    (ht : t ∈ Icc 0 T) (hc : OnCell T δ a) (he : Equation α T P δ e f p Z a t)
    (hr : SmoothPeriodic (scalar hP T f δ p Z t))
    {b : Field} (hb : SmoothPeriodic b) (eq : a t =ᵐ[volume.restrict cell] b) :
    Advected α T δ (scalar hP T f δ p Z) t (Synthesis.velocity α b) := by
  let g := scalar hP T f δ p Z
  have hh := GlobalEnergy.smul_reg hr (δ^α)
  have hd' (z : Point) (hl : 3/4 < |z.2|) (hj : |z.2| < 5/4) :
      DifferentiableAt ℝ (PeriodicYoung.potential α δ (a t)) z ∧
      rotatedGradient (Synthesis.potential α b) (δ • z) =
        δ • rotatedGradient (PeriodicYoung.potential α δ (a t)) z := by
    refine ⟨PeriodicYoung.potential_differentiable ha hu hδ hd (hc.integrable t ht)
      (hc.support t ht) hl hj,?_⟩
    rw [← Synthesis.velocity_as_potential hu.le hb]
    exact PeriodicYoung.stream_true_velocity ha hu hδ hd (hc.support t ht) hb eq hl.le hj.le
  have h := transport (a := δ^α) (t := t) (torus_kernel ha hu)
    hP hw hδ hs hT hf A hn (by rw [hN]; exact hper) ht
    hh.1.continuous hh.2 (Synthesis.moments hh).summable
    (Synthesis.potential_regular hu.le hb).2 hd' he
  rw [Synthesis.velocity_as_potential hu.le hb]
  exact true_transport (g := g) (Φ := fun _ => Synthesis.potential α b)
    (Real.rpow_pos_of_pos hδ α).ne' hu.le hh h.2

theorem physical (ha : 1 < α) (hu : α < 2)
    (hP : 0 < P) (hw : 5/2 < P) (hδ : 0 < δ) (hd : δ ≤ 1) (hs : δ * P = 2*π)
    (hT : 0 < T) (hf : 0 < f) (h : Band.Bump e φ)
    (A : Admissible e (Icc (-T) 0) (signedDensity φ) Z)
    {N : ℕ} (hN : f*P = 2*π*N)
    (hper : ∀ s ∈ Icc (-T) 0, ∀ y ∈ bands e, Function.Periodic (fun x => Z ((s,x),y)) (2*π*N))
    (hB : 0 ≤ B) (hb : Fifth e T f B Z)
    {b : ℕ → ℝ} (hb' : ∀ i, 0 ≤ b i) (hi : AtStart e T f b Z)
    (hc : OnCell T δ a)
    (he : ∀ t ∈ Icc 0 T, Equation α T P δ e f (signedDensity φ) Z a t) :
    let g := scalar hP T f δ (signedDensity φ) Z
    COne T g ∧ ∀ t ∈ Icc 0 T, SmoothPeriodic (g t) ∧
      Advected α T δ g t (rotatedGradient (PeriodicYoung.stream α δ (a t))) ∧
      ∀ r : Field, SmoothPeriodic r → a t =ᵐ[volume.restrict cell] r →
        Advected α T δ g t (Synthesis.velocity α r) := by
  intro g
  obtain ⟨C,_,hC⟩ := uniform_fifth A.positive A.narrow h hB
  have h₅ := hC hP hw hδ hT A hb
  obtain ⟨K,_,hK⟩ := uniform_start A.positive A.narrow h hb'
  have hinfty := (hK hP hw hδ hT A hi).1
  obtain ⟨M,hM⟩ := hc.mass
  obtain ⟨h₁,h₂,h₃⟩ := PeriodicYoung.stream_uniform ha hu hδ hd hc.integrable hM
  have hn := normalized h A.narrow
  have H := all_time (B := C/δ^5) (Φ := fun t => PeriodicYoung.stream α δ (a t))
    (Ψ := fun t => PeriodicYoung.potential α δ (a t))
    ha hu hP hw hδ hs hT hf A hn hN hper (fun t ht => (h₅ t ht).1)
    (fun t ht i hi x => remove_scale hδ hd hi ((h₅ t ht).2 i hi x)) hinfty
    (fun t ht => ⟨h₁ t ht,h₂ t ht⟩) h₃
    (fun t ht _ h₁ h₂ => ⟨PeriodicYoung.potential_differentiable ha hu hδ hd
      (hc.integrable t ht) (hc.support t ht) h₁ h₂,
      PeriodicYoung.stream_velocity ha hu hδ hd (hc.support t ht) h₁.le h₂.le⟩) he
  refine ⟨scalar_C1 hP hw hT A hn f δ,fun t ht => ⟨(H t ht).1,(H t ht).2,?_⟩⟩
  exact fun _ hr eq => physical_prefix ha hu hP hw hδ hd hs hT hf A hn hN
    (hper _ (first_mem ht)) ht hc (he t ht) (H t ht).1 hr eq

end GsqgSingular.FirstProfile

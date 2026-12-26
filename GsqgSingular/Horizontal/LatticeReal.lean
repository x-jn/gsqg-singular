/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.Horizontal.LatticePhysical
public import GsqgSingular.Horizontal.LatticeDiff
public import GsqgSingular.Horizontal.LatticeWeighted
public import GsqgSingular.Horizontal.Paired

@[expose] public section

/-!
# Real graphs and the true periodic kernel on a capped lattice

Hermitian symmetry produces the real field on the two bands. For a
signed bump, analytic maps in the same Banach space realize the full
and periodic graph increments. Their difference obeys the small
periodic error estimate with a time multiplier on the varying input.
-/

noncomputable section
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 950000
open Set MeasureTheory
open scoped ENNReal ComplexConjugate
namespace GsqgSingular.Horizontal.Capped
open VerticalJet GraphLevel

variable {T : Type*} [TopologicalSpace T] [CompactSpace T]
    {G : Grid} {K : ℝ≥0∞} {W : Weights T} {m : ℕ} {ε α : ℝ}
    {u : Space G K W (domain ε) m}

def Hermitian (u : Space G K W (domain ε) m) :=
  ∀ (j : ℤ) (t : T) (y : domain ε),
    value 0 (coeff u (-j) t) y = conj (value 0 (coeff u j t) y)

def field (u : Space G K W (domain ε) m) (t : T) : Field :=
  KernelData.graph (plain G K W (domain ε) m u) t

theorem field_measurable (u : Space G K W (domain ε) m) (t : T) : Measurable (field u t) :=
  KernelData.graph_measurable _ _

theorem Hermitian.plain (h : Hermitian u) :
    KernelData.Hermitian (Capped.plain G K W (domain ε) m u) := by
  apply ae_iff.mpr
  intro j t y
  rw [← G.freq_neg, plain_coeff, plain_coeff]
  exact h j t y

theorem Hermitian.represents (h : Hermitian u) (t : T) :
    Represents u t (field u t) := by
  intro x hx
  have he := h.plain.represents t x hx
  rw [Weights.synth_atTime, synth_plain] at he
  exact he

/-- Simultaneous realization. The variable s selects output indices and
σ is a continuous scalar weight applied after both potentials are formed. -/
structure PeriodicPair (α L δ : ℝ) (p : ℝ → ℝ) (C : ℝ)
    (F H : Space G K W (domain ε) m → Space G K W (domain ε) m) : Prop where
  analytic : ∀ u, ‖u‖ ≤ 1/32 → AnalyticAt ℂ F u ∧ AnalyticAt ℂ H u
  physical : ∀ u, ‖u‖ ≤ 1/32 → Hermitian u → ∀ (t : T) (x : Point) (hx : x.2 ∈ domain ε),
    observe G K W m t x.1 ⟨x.2,hx⟩ (F u) =
      ((graphPotential (Riesz.G α) (W.ω t) p (field u t) x -
        graphPotential (Riesz.G α) (W.ω t) p 0 x : ℝ) : ℂ) ∧
    observe G K W m t x.1 ⟨x.2,hx⟩ (H u) =
      ((graphPotential (onPeriod L (periodicKernel α δ)) (W.ω t) p (field u t) x -
        graphPotential (onPeriod L (periodicKernel α δ)) (W.ω t) p 0 x : ℝ) : ℂ)
  estimate : ∀ u v, ‖u‖ ≤ 1/32 → ‖v‖ ≤ 1/32 → ∀ (s : Set ℤ) (σ : C(T, ℂ)),
    let M := (clock G K W (domain ε) m σ).map
    ‖(project G K W s).map (domain ε) m
      (M ((H u - F u) - (H v - F v)))‖ ≤ C * L^(1-α) * ‖M (u-v)‖

variable [FirstCountableTopology T]

set_option maxHeartbeats 1800000 in
/-- The same constant works for all lattice spacings, caps, radii,
clocks and large periods. This uses the actual Green kernels. -/
theorem signed_periodic (ha : 1 < α) (hb : α < 2) {φ : ℝ → ℝ} (hφ : Band.Bump ε φ)
    (he : 0 < ε) (he' : ε ≤ 1/10) (hm : 0 < m) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ L δ : ℝ, 0 < δ → 64 < L → δ*L = 2*Real.pi →
      ∀ (G : Grid) (K : ℝ≥0∞) (W : Weights T), (∀ t, W.w t ≤ 1) →
      ∃ F H : Space G K W (domain ε) m → Space G K W (domain ε) m,
        PeriodicPair α L δ (signedDensity φ) C F H := by
  obtain ⟨Q,hQ⟩ := KernelData.paired_jet hφ m
  refine ⟨ErrorMode.Family.lipschitzCost m α Q (1/32),?_,?_⟩
  · have hq := (hQ.profile (Nat.zero_le _)).nonneg
    have hc := errorSize_nonneg ha hb
    have hα := sub_pos.mpr ha
    unfold ErrorMode.Family.lipschitzCost Series.majorant
    exact tsum_nonneg fun _ => by positivity
  intro L δ hd hL hs G K W hw
  let D := ErrorMode.fromProfile ⟨ha,hb,hd,hL,hs⟩ he he' hm hQ
  let P := graph G W D.toKernelData hw
  let Q' := correction G W D hw
  let F := (P.series K).sum
  let E := (Q'.series K).sum
  refine ⟨F,fun u => F u + E u,?_,?_,?_⟩
  · intro u hu
    have hu' : 8*‖u‖ < 1 := by linarith
    exact ⟨P.analytic hu', (P.analytic hu').add (Q'.analytic hu')⟩
  · intro u hu hr t x hx
    have hf := field_measurable u t
    have hrep := hr.represents t
    have hF := graph_physical D.toKernelData (q := signedDensity φ) rfl
      (κ := Riesz.G α) (GraphKernel.agrees_full _ _) hw hu hf hrep x hx
    have hE := correction_physical D (q := signedDensity φ) rfl hw hu hf hrep x hx
    refine ⟨hF,?_⟩
    rw [map_add]
    refine (congrArg₂ (· + ·) hF hE).trans ?_
    have ha' : D.α = α := rfl
    have hL' : D.L = L := rfl
    have hd' : D.δ = δ := rfl
    simp only [ErrorMode.errorPotential, ha', hL', hd', Complex.ofReal_sub]
    ring
  · intro u v hu hv s σ
    simp only [add_sub_cancel_left]
    exact periodic_weighted hw D σ s (by norm_num) hu hv

end GsqgSingular.Horizontal.Capped

/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.PreparedYoungCharge
public import GsqgSingular.PreparedYoungPrincipal
public import GsqgSingular.CarrierStripStrong

@[expose] public section

/-!
# The prepared principal wave and polynomial harmonics

The exact principal solution takes the place of the frozen first
harmonic. The finite higher harmonics retain both signs of every
frequency and the zero Fourier mode of the primitive.
-/

noncomputable section
set_option synthInstance.maxHeartbeats 150000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1300000
open Set Real Filter
open scoped ENNReal
namespace GsqgSingular.PreparedYoung.Packet
open Horizontal Horizontal.VerticalJet Horizontal.Capped
open LateGraph (Moving CutBound)
open Carrier Carrier.Lift
open Carrier.Principal (InTime ell)
open StripTimes (epsilon q nextScale)
open PacketBudget (radius radius_pos coefficientData)

variable {α ε K C Ω M Q Δ B c A l : ℝ} {m i p d : ℕ} {P : Moving} {G : Grid}
    {φ : ℝ → ℝ} {f : ℝ → ℂ} {Z : Coeff} {D : coefficientData}

theorem shell_moment {u : P.Paths G K (domain ε) m}
    (h : Allowance.Strong P G K m u C (P.L^d)) : Moment C (square P d) u := by
  obtain ⟨g,hs,hg,he,hu⟩ := h
  refine ⟨g,hs,hg,he,fun j t => ?_⟩
  rw [square,← mul_assoc]
  refine le_trans ?_ (hu j t)
  rw [PacketBudget.gridWeight,PacketBudget.multiplier,mul_comm _ (exp _)]
  have hh : exp (P.W.ρ t * min |G.freq j| K) ≤ exp (P.radius t * |G.freq j|) :=
    exp_le_exp.mpr (mul_le_mul_of_nonneg_left (min_le_left ..) (P.W.ρ_nonneg t))
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hh (by positivity))
    (norm_nonneg _)


def profileCost (Ω M : ℝ) (m : ℕ) := pairCost Ω (1+M) m
def tailPrice (Ω : ℝ) (p : ℕ) (D : coefficientData) (m : ℕ) :=
  tailCost Ω Ω p D (m+m)
def auxPrice (α Ω Q : ℝ) (p : ℕ) (D : coefficientData) (m : ℕ) :=
  primitiveCharge p α Ω Q Ω D (m+m)
def remPrice (α Ω Q M B : ℝ) (p : ℕ) (D : coefficientData) (m : ℕ) :=
  remCost p B (profileCost Ω M m) (tailPrice Ω p D m) (auxPrice α Ω Q p D m)
def fullPrice (α Ω Q M B : ℝ) (p : ℕ) (D : coefficientData) (m : ℕ) :=
  B * log 2 * profileCost Ω M m + 3 * remPrice α Ω Q M B p D m

section
variable (P : Moving) (G : Grid) (K : ℝ) (m : ℕ)
    (s : Solution α ε P.f (P.L^(-40:ℝ)) φ f p Z)
    (H : Region α ε P.f φ) (res : Resolves α ε P.f (P.L^(-40:ℝ)) φ)
    (hΩ : P.f ≤ Ω) (h₁ : 1 ≤ Ω) (hd : ∀ a, ∀ z ∈ pairs p, 0 ≤ D a z)
    (hc : Entries p ε (P.L^(-40:ℝ)) Z D) (hr : P.r₀ ≤ P.L^(-78:ℝ))

include H res hΩ h₁ hd hc hr
theorem harmonics
    (hq : GraphKernel.ProfileJet ε (m+m+1) (fun t => (GraphLevel.signedDensity φ t : ℂ)) Q) :
    (∀ j ∈ Finset.Icc 2 p, Moment (tailPrice Ω p D m) (square P 2)
      (Allowance.shellPath P G K m s.regular j)) ∧

    (∀ j ∈ Finset.Icc 2 p, Moment (auxPrice α Ω Q p D m) (square P 40)
      (Allowance.shellPath P G K m (s.prim_regular H) j)) :=
  ⟨fun _ hj => shell_moment (Allowance.strong_wave P G K m s H res hΩ h₁ hd hc hr hj),
   fun _ hj => shell_moment (Allowance.strong_primitive P G K m s H res hΩ h₁ hd hc hr hj hq)⟩

end

section
variable (P : Moving) (G : Grid) (K : ℝ) (m : ℕ)
    (s : Solution α ε P.f (P.L^(-40:ℝ)) φ f p Z)
    (H : Region α ε P.f φ)
    (hK : 0 ≤ K) (Δ : ℝ) (U : C(P.Time,Jet (domain ε) m))

def vZero : P.Paths G K (domain ε) m :=
  initial (P.admissible hK) Δ p
    (ell G (ENNReal.ofReal K) P.W H.small H.upper U)
    (Carrier.Principal.primitive G (ENNReal.ofReal K) P.W H.small H.upper U)
    (Allowance.shellPath P G K m s.regular)
    (Allowance.shellPath P G K m (s.prim_regular H))

def uZero : P.Paths G K (domain ε) m :=
  primitive (P.admissible hK) Δ p
    (Carrier.Principal.primitive G (ENNReal.ofReal K) P.W H.small H.upper U)
    (Allowance.shellPath P G K m (s.prim_regular H))

def vRest : P.Paths G K (domain ε) m :=
  remainder (P.admissible hK) Δ p
    (Carrier.Principal.primitive G (ENNReal.ofReal K) P.W H.small H.upper U)
    (Allowance.shellPath P G K m s.regular)
    (Allowance.shellPath P G K m (s.prim_regular H))

theorem vZero_eq :
    vZero P G K m s H hK Δ U =
      win (P.admissible hK) Δ (ell G (ENNReal.ofReal K) P.W H.small H.upper U) +
        vRest P G K m s H hK Δ U :=
  decompose ..


variable (res : Resolves α ε P.f (P.L^(-40:ℝ)) φ)
    (hΩ : P.f ≤ Ω) (h₁ : 1 ≤ Ω) (hd : ∀ a, ∀ z ∈ pairs p, 0 ≤ D a z)
    (hc : Entries p ε (P.L^(-40:ℝ)) Z D) (hr : P.r₀ ≤ P.L^(-78:ℝ))
    (hq : GraphKernel.ProfileJet ε (m+m+1) (fun t => (GraphLevel.signedDensity φ t : ℂ)) Q)
    {u : Jet (domain ε) m} (ht : InTime P i u U) (hQ : 1 ≤ P.Q)
    (hu : ‖u‖ ≤ M) (hb : CutBound G Δ 0 m K P.base B c)

include res hΩ h₁ hd hc hr hq ht hQ hu hb
theorem vZero_cost (hΔ : 1 ≤ Δ) (hp : P.Q^i ≤ exp (P.h * P.S)) :
    Moment (fullPrice α Ω Q M B p D m) (fun _ => P.r₀)
      (vZero P G K m s H hK Δ U) := by
  obtain ⟨h₁',h₂'⟩ := harmonics P G K m s H res hΩ h₁ hd hc hr hq
  obtain ⟨h₃,h₄⟩ := principal G K H.small H.upper ht hQ hΩ hu
  exact initial_cost hK hb hΔ hr hp h₃ h₄ h₁' h₂'


theorem vRest_cost (hΔ : 0 < Δ) :
    Moment (remPrice α Ω Q M B p D m) (remSize P i Δ)
      (vRest P G K m s H hK Δ U) := by
  obtain ⟨h₁',h₂'⟩ := harmonics P G K m s H res hΩ h₁ hd hc hr hq
  exact rem_cost hK hb hΔ (principal G K H.small H.upper ht hQ hΩ hu).2 h₁' h₂'

end

theorem vRest_strong (P : Moving) (G : Grid) (K : ℝ) (m : ℕ)
    (s : Solution α ε P.f (P.L^(-40:ℝ)) φ f p Z) (H : Region α ε P.f φ)
    (hK : 0 ≤ K) (Δ : ℝ) (U : C(P.Time,Jet (domain ε) (m+1)))
    (res : Resolves α ε P.f (P.L^(-40:ℝ)) φ)
    (hΩ : P.f ≤ Ω) (h₁ : 1 ≤ Ω) (hd : ∀ a, ∀ z ∈ pairs p, 0 ≤ D a z)
    (hc : Entries p ε (P.L^(-40:ℝ)) Z D) (hr : P.r₀ ≤ P.L^(-78:ℝ))
    (hq : GraphKernel.ProfileJet ε ((m+1)+(m+1)+1)
      (fun t => (GraphLevel.signedDensity φ t : ℂ)) Q)
    {u : Jet (domain ε) (m+1)} (ht : InTime P i u U) (hQ : 1 ≤ P.Q)
    (hu : ‖u‖ ≤ M) (hb : CutBound G Δ 0 (m+1) K P.base B c)
    (S : P.Stretch) (hΔ : 0 < Δ) (hp : P.Q^i ≤ exp (P.h * P.S))
    (hcost : q l ^ A / Δ ≤ epsilon l ^ 3)
    (he : q l ^ A * exp (-(P.h * P.S)) ≤ epsilon l ^ 3) (he' : epsilon l ≤ 1)

    (hA : ∀ t, max 1 (S.lam t) ≤ q l ^ A)
    (hl : ∀ t : P.Time, (t:ℝ) ∈ P.J → S.lam t ≤ Ω) :
    PreparedYoung.Strong P S (((m+1:ℝ)*(Ω+3))*remPrice α Ω Q M B p D (m+1))
      (highSize P l) (project (vRest P G K (m+1) s H hK Δ U)) := by
  obtain ⟨hz,hw⟩ := harmonics P G K (m+1) s H res hΩ h₁ hd hc hr hq
  exact rem_strong hK hb hΔ hr hp h₁ hcost he he' hA hl
    (principal G K H.small H.upper ht hQ hΩ hu).2 hz hw

end GsqgSingular.PreparedYoung.Packet

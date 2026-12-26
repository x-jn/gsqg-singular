/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.CarrierStripStretchedCut

@[expose] public section

/-!
# Frozen response at a cutoff value with a uniform analytic margin

Every operator evaluation uses a constant input multiplier. The
nonlinear expansion converges in the physical norm and the discounted
error bounds are valid on both time intervals.
-/

noncomputable section

namespace GsqgSingular.Carrier.Lift
open Set MeasureTheory Horizontal Horizontal.VerticalJet Horizontal.Weights
open Horizontal.KernelData (Strip)
open scoped ENNReal ComplexConjugate
open LateGraph PreparedYoung.Packet PacketBudget Filter
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 800000

set_option synthInstance.maxSize 512
set_option maxHeartbeats 1800000

namespace Allowance
variable {α ε Ω B C c β : ℝ} {p m : ℕ} {Z : Coeff} {φ : ℝ → ℝ} {f : ℝ → ℂ}
    {D : coefficientData} {P : LateGraph.Moving} {G : Capped.Grid} {K : ℝ}
    {hK : 0 ≤ K} {Δ : ℝ} {s : Solution α ε P.f (P.L^(-40:ℝ)) φ f p Z}
    {H : Region α ε P.f φ}

theorem frozenInput_small (hp : 1 ≤ p) (res : Resolves α ε P.f (P.L^(-40:ℝ)) φ)
    (hΩ : P.f ≤ Ω) (hd : ∀ a, ∀ z ∈ pairs p, 0 ≤ D a z)
    (hc : Entries p ε (P.L^(-40:ℝ)) Z D) (hr : P.r₀ ≤ P.L^(-78:ℝ))
    (hs : totalCost Ω Ω p D m * P.L^(-78:ℝ) ≤ 1/128)
    (T : Moving.Stretch P) (hT : ∀ t, T.lam t = P.f) {a : ℝ} (ha : |a| ≤ 1)
    (H : Region α ε P.f φ) (s : Solution α ε P.f (P.L^(-40:ℝ)) φ f p Z) :
    ‖T.toPlain (frozenInput P G K m s.regular p a)‖ ≤ 1/128 := by
  have hω (t) : T.plain.ω t ≤ Ω := (hT t).trans_le hΩ
  have hu := (strip_at_scale (integers G) m s H res hp hd hc hω
    (P.fpos.le.trans hΩ) (radius_le P hΩ) P.large (fun _ => rfl)
    (scaled_limit P hr ha)).2.2.trans hs
  rw [toPlain_input,lattice]
  exact (toGrid_norm _).trans hu

def FrozenOutput (P : LateGraph.Moving) (G : Capped.Grid) (K : ℝ) (m : ℕ)
    (hK : 0 ≤ K) (Δ : ℝ) (s : Solution α ε P.f (P.L^(-40:ℝ)) φ f p Z)
    (H : Region α ε P.f φ) (C : ℝ) : Prop :=
  Localized P G K m hK Δ s H C ∧
  ∀ (T : Moving.Stretch P), (∀ t, T.lam t = P.f) →
    (∀ a : ℝ, |a| ≤ 1 → ‖T.toPlain (frozenInput P G K m s.regular p a)‖ ≤ 1/128) ∧
    ∀ (F : KernelData ε m), F.α = α → F.c = GraphKernel.greenConstant α →
      F.χ = (fun _ => 1) → F.q = (fun y => (GraphLevel.signedDensity φ y : ℂ)) →
      ∀ (t : P.Time) (x : ℝ) (y : domain ε),
        Capped.observe G (ENNReal.ofReal K) P.W m t x y (extracted P G K m hK Δ s H) =
          Capped.observe G (ENNReal.ofReal K) P.W m t x y
            (T.Q F (frozenInput P G K m s.regular p (eta G Δ 0 x)))

theorem frozen_output (α Ω β : ℝ) (b : Band.Bump ε φ) (m : ℕ)
    (hd : ∀ a, ∀ z ∈ pairs (PacketBudget.degree β), 0 ≤ D a z)
    (hB : 0 ≤ B) :
    ∀ᶠ L : ℝ in atTop,
      ∀ (P : LateGraph.Moving), P.L = L → P.f ≤ Ω → P.r₀ ≤ P.L^(-78:ℝ) →
      ∀ {f : ℝ → ℂ} {Z : Coeff}
        (s : Solution α ε P.f (P.L^(-40:ℝ)) φ f (PacketBudget.degree β) Z)
        (H : Region α ε P.f φ),
      Resolves α ε P.f (P.L^(-40:ℝ)) φ →
      Band.SmoothWave ε φ (α-1) P.f (P.L^(-40:ℝ)) f →
      Entries (PacketBudget.degree β) ε (P.L^(-40:ℝ)) Z D →
      ∀ (G : Capped.Grid) (K : ℝ) (hK : 0 ≤ K) (Δ : ℝ) {c : ℝ},
        CutBound G Δ 0 m K P.base B c →
        FrozenOutput P G K m hK Δ s H (P.L^(-3*β)) := by
  have hp : 1 ≤ PacketBudget.degree β := Nat.le_trans (by decide : 1 ≤ 2) (degree_ge β)
  obtain ⟨C,_,hC⟩ := cut_result α Ω b m hp hd hB
  filter_upwards [hC,cost_small C β,unweighted_small Ω (PacketBudget.degree β) D m]
    with L hu hv hw
  intro P hL hΩ hr f Z s H res hf hc G K hK Δ c hb
  subst L
  have hl := hu P rfl hΩ hr s H res hf hc G K hK Δ hb
  have he : Localized P G K m hK Δ s H (P.L^(-3*β)) :=
    ⟨hl.1,hl.2.1.trans (mul_le_mul_of_nonneg_left hv P.rpos.le),
      hl.2.2.1.trans (mul_le_mul_of_nonneg_left hv P.re_pos.le),hl.2.2.2⟩
  refine ⟨he,fun T hT => ⟨fun _ ha => frozenInput_small hp res hΩ hd hc hr hw T hT ha H s,?_⟩⟩
  intro F hα hq hχ hq' t x y
  exact he.Q_eq hp hb res hf hΩ hd hc hr (hw.trans (by norm_num))
    T hT F hα hq hχ hq' t x y

end Allowance
end GsqgSingular.Carrier.Lift

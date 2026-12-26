/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.PacketBudgetResidual
public import GsqgSingular.PacketBudgetTrailingMoving

@[expose] public section

/-!
# Coefficient norm for the residual of the localized packet

The first result supplies an actual path. The second allows a
separately constructed Fourier path for the frozen polynomial.
No pointwise-to-norm inequality is used in either direction.
-/

noncomputable section
namespace GsqgSingular.PacketBudget
open Horizontal Horizontal.Capped Horizontal.VerticalJet StripTimes
open LateGraph (Moving CutBound eta)
open PreparedYoung.Packet (series)
open Carrier.Lift.Allowance (shellPath)
open LateStart (localized pureWave pureTail)
set_option synthInstance.maxHeartbeats 190000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1100000

variable {P : Moving} {l H C B c ε α : ℝ} {m p : ℕ} {Z : Carrier.Coeff}
    {φ χ lam : ℝ → ℝ} {D : KernelData ε m}

theorem TrailingCommutator.residual
    (h : TrailingCommutator P l α ε H C m p φ χ lam Z)
    (S : P.Stretch) (hs : ∀ t : P.Time, S.lam t = lam t)
    (hD : KernelMatch D χ (radius α 20 l) α φ)
    (hχ : ∀ s, |s| ≤ 1/2 → χ s = 1) (hd : 8 ≤ radius α 20 l)
    (hK : 0 ≤ cap C l)
    (hb : CutBound (LateGraph.grid H l) (radius α 30 l) 0 m (cap C l) P.base B c)
    (hp : 1 ≤ p) (hZ : ∀ j k, Carrier.Regular ε (Z j k))
    (hreal : ∀ b x y, (Carrier.displacement p Z b (x,y) : ℂ) =
      Carrier.polynomial p Z b x y) :
    let G := LateGraph.grid H l
    let K := cap C l
    let Δ := radius α 30 l
    let X := shellPath P G K m hZ
    let b := fun x => (eta G Δ 0 x:ℂ)
    let U := localized (P.admissible hK) Δ p X
    let L := (S.kernel D).act G K
    ‖S.toPlain U‖ ≤ 1/32 → (∀ x, ‖S.toPlain (pureWave p (b x) X)‖ ≤ 1/32) →
    ∃ E : LayerWork P l H C ε m,
      ‖E‖ ≤ 2 * epsilon l^3 ∧ P.workMass E ≤ 4 * epsilon l^3 ∧
      ∀ (t : P.Time) x (y : domain ε),
        let O := observe G (ENNReal.ofReal K) P.W m t x y
        workValue E x t y = O (L (series (P.admissible hK) Δ p X) + S.Q D U) -
          O (L (pureTail p (b x) X) + S.Q D (pureWave p (b x) X)) := by
  intro G K Δ X b U L hu hv
  obtain ⟨E,hE,hM,he⟩ := h
  refine ⟨E,hE,hM,fun t x y => ?_⟩
  have ht := packet_residual_observe S hD hχ hd hK hb hp hZ hreal t x y hu (hv x)
  rw [hs] at ht
  exact (he t x y).trans ht.symm

theorem TrailingCommutator.residual_bound
    (h : TrailingCommutator P l α ε H C m p φ χ lam Z)
    (S : P.Stretch) (hs : ∀ t : P.Time, S.lam t = lam t)
    (hD : KernelMatch D χ (radius α 20 l) α φ)
    (hχ : ∀ s, |s| ≤ 1/2 → χ s = 1) (hd : 8 ≤ radius α 20 l)
    (hK : 0 ≤ cap C l)
    (hb : CutBound (LateGraph.grid H l) (radius α 30 l) 0 m (cap C l) P.base B c)
    (hp : 1 ≤ p) (hZ : ∀ j k, Carrier.Regular ε (Z j k))
    (hreal : ∀ b x y, (Carrier.displacement p Z b (x,y) : ℂ) =
      Carrier.polynomial p Z b x y) :
    let G := LateGraph.grid H l
    let K := cap C l
    let Δ := radius α 30 l
    let X := shellPath P G K m hZ
    let b := fun x => (eta G Δ 0 x:ℂ)
    let U := localized (P.admissible hK) Δ p X
    let L := (S.kernel D).act G K
    ‖S.toPlain U‖ ≤ 1/32 → (∀ x, ‖S.toPlain (pureWave p (b x) X)‖ ≤ 1/32) →
    ∀ V : LayerWork P l H C ε m,
      (∀ (t : P.Time) x (y : domain ε), workValue V x t y =
        observe G (ENNReal.ofReal K) P.W m t x y
          (L (pureTail p (b x) X) + S.Q D (pureWave p (b x) X))) →
      let E := L (series (P.admissible hK) Δ p X) + S.Q D U - V
      ‖E‖ ≤ 2 * epsilon l^3 ∧ P.workMass E ≤ 4 * epsilon l^3 := by
  intro G K Δ X b U L hu hv V hV
  apply h.difference D.small D.upper
  intro t x y
  have ht := packet_residual_observe S hD hχ hd hK hb hp hZ hreal t x y hu (hv x)
  rw [hs] at ht
  rw [hV]
  exact ht

end GsqgSingular.PacketBudget

/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.PacketBudgetPlain
public import GsqgSingular.PacketBudgetShells

@[expose] public section

/-!
# Live minus frozen residual after the linear carrier is removed

The diagonal acts on the tail beginning with the second shell.
The nonlinear graph action takes the entire packet. The field
with frozen amplitude is evaluated at the same observation point.
-/

noncomputable section
namespace GsqgSingular.PacketBudget
open Horizontal Horizontal.Capped Horizontal.VerticalJet
open LateGraph (Moving CutBound eta eta_continuous)
open PreparedYoung.Packet (layer series)
open Carrier.Lift.Allowance (shellPath)
open LateStart (localized pureWave pureTail)
set_option synthInstance.maxHeartbeats 190000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1100000

variable {P : Moving} {G : Grid} {K Δ B c ε α d : ℝ} {m p : ℕ} {Z : Carrier.Coeff}
    {φ χ : ℝ → ℝ} {D : KernelData ε m}

theorem packet_residual_observe (S : P.Stretch) (hD : KernelMatch D χ d α φ)
    (hχ : ∀ s, |s| ≤ 1/2 → χ s = 1) (hd : 8 ≤ d)
    (hK : 0 ≤ K) (hb : CutBound G Δ 0 m K P.base B c)
    (hp : 1 ≤ p) (hZ : ∀ j k, Carrier.Regular ε (Z j k))
    (hreal : ∀ b x y, (Carrier.displacement p Z b (x,y) : ℂ) =
      Carrier.polynomial p Z b x y)
    (t : P.Time) (x : ℝ) (y : domain ε) :
    let X := shellPath P G K m hZ
    let b := (eta G Δ 0 x:ℂ)
    let U := localized (P.admissible hK) Δ p X
    let V := pureWave p b X
    let L := (S.kernel D).act G K
    let O := observe G (ENNReal.ofReal K) P.W m t x y
    ‖S.toPlain U‖ ≤ 1/32 → ‖S.toPlain V‖ ≤ 1/32 →
      O (L (series (P.admissible hK) Δ p X) + S.Q D U) -
      O (L (pureTail p b X) + S.Q D V) =
        trailingError χ d α φ (S.lam t) Z p (P.r t) (eta G Δ 0) x y := by
  intro X b U V L O hu hv
  let U₁ := layer (P.admissible hK) Δ 1 (X 1)
  let V₁ := b^1 • X 1
  let U₂ := series (P.admissible hK) Δ p X
  let V₂ := pureTail p b X
  have hloc : U = U₁ + U₂ :=
    shell_decomposition hp (fun j => layer (P.admissible hK) Δ j (X j))
  have hpure : V = V₁ + V₂ := shell_decomposition hp (fun j => b^j • X j)
  refine (congrArg₂ (fun a b : ℂ => a-b)
    (observe_reduced S D U U₁ U₂ hloc hu t x y)
    (observe_reduced S D V V₁ V₂ hpure hv t x y)).trans ?_
  refine observe_trailing (r := P.r t) hD hχ hd hZ (eta_continuous G Δ 0).measurable
    hreal S.plain_le t x y (S.toPlain U) (S.toPlain V) (S.toPlain U₁) (S.toPlain V₁)
    hu hv ?_ ?_ ?_ ?_
  · intro X Y
    exact (observe_plain S U t X Y).trans ((localized_pair (P := P) hK hb hZ p t X Y).1)
  · intro X Y
    exact (observe_plain S V t X Y).trans ((pure_pair P G K m hZ p (eta G Δ 0 x) t X Y).1)
  · intro X Y
    exact (observe_plain S U₁ t X Y).trans ((localized_pair (P := P) hK hb hZ p t X Y).2)
  · intro X Y
    exact (observe_plain S V₁ t X Y).trans ((pure_pair P G K m hZ p (eta G Δ 0 x) t X Y).2)

end GsqgSingular.PacketBudget

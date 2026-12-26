/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.LateStartFields
public import GsqgSingular.CarrierStripModes
public import GsqgSingular.Horizontal.LatticePhysical

@[expose] public section

/-!
# Live and frozen observations of the carrier shells

The moving amplitude is part of shellPath. For a frozen scalar b
the kth homogeneous shell is multiplied by b to the power k.
The live scalar multiplier is the kth power of the physical cutoff.
-/

noncomputable section
namespace GsqgSingular.PacketBudget
open Horizontal Horizontal.Capped Horizontal.VerticalJet
open LateGraph (Moving CutBound eta)
open PreparedYoung.Packet (layer series eval_layer)
open Carrier.Lift.Allowance (shellPath shellPath_observe)
open LateStart (localized pureWave pureTail)
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 860000

variable {P : Moving} {G : Grid} {K Δ B c ε : ℝ} {m p : ℕ} {Z : Carrier.Coeff}

theorem shell_decomposition {X : Type*} [AddCommMonoid X] (hp : 1 ≤ p) (F : ℕ → X) :
    ∑ j ∈ Finset.Icc 1 p, F j = F 1 + ∑ j ∈ Finset.Icc 2 p, F j := by
  have he : Finset.Icc 1 p = insert 1 (Finset.Icc 2 p) := by
    ext
    simp only [Finset.mem_insert,Finset.mem_Icc]
    omega
  rw [he,Finset.sum_insert (by simp)]

theorem localized_pair (hK : 0 ≤ K) (hb : CutBound G Δ 0 m K P.base B c)
    (hZ : ∀ j k, Carrier.Regular ε (Z j k)) (p : ℕ) (t : P.Time) (x : ℝ) (y : domain ε) :
    let X := shellPath P G K m hZ
    let O := observe G (ENNReal.ofReal K) P.W m t x y
    O (localized (P.admissible hK) Δ p X) = Carrier.polynomial p Z (P.r t * eta G Δ 0 x) x y ∧
    O (layer (P.admissible hK) Δ 1 (X 1)) =
      ((P.r t * eta G Δ 0 x:ℝ):ℂ) * Carrier.synth Z 1 x y := by
  intro X O
  have hh (j) : O (layer (P.admissible hK) Δ j (X j)) =
      ((P.r t * eta G Δ 0 x:ℝ):ℂ)^j * Carrier.synth Z j x y := by
    refine (eval_layer (P.admissible hK) hb x t y j (X j)).trans ?_
    rw [mul_comm (P.r t),Complex.ofReal_mul,mul_pow,mul_assoc]
    exact congrArg (fun v : ℂ => (eta G Δ 0 x:ℂ)^j * v) (shellPath_observe P G K m hZ j t x y)
  constructor
  · rw [localized,map_sum,Carrier.polynomial]
    exact Finset.sum_congr rfl fun j _ => hh j
  · simpa only [pow_one] using hh 1

theorem pure_pair (P : Moving) (G : Grid) (K : ℝ) (m : ℕ)
    (hZ : ∀ j k, Carrier.Regular ε (Z j k)) (p : ℕ) (b : ℝ) (t : P.Time) (x : ℝ) (y : domain ε) :
    let X := shellPath P G K m hZ
    let O := observe G (ENNReal.ofReal K) P.W m t x y
    O (pureWave p (b:ℂ) X) = Carrier.polynomial p Z (P.r t * b) x y ∧
    O ((b:ℂ)^1 • X 1) = ((P.r t * b:ℝ):ℂ) * Carrier.synth Z 1 x y := by
  intro X O
  have hh (j) : O ((b:ℂ)^j • X j) = ((P.r t * b:ℝ):ℂ)^j * Carrier.synth Z j x y := by
    rw [map_smul,smul_eq_mul,mul_comm (P.r t),Complex.ofReal_mul,mul_pow,mul_assoc]
    exact congrArg (fun v : ℂ => (b:ℂ)^j * v) (shellPath_observe P G K m hZ j t x y)
  constructor
  · rw [pureWave,map_sum,Carrier.polynomial]
    exact Finset.sum_congr rfl fun j _ => hh j
  · simpa only [pow_one] using hh 1

end GsqgSingular.PacketBudget

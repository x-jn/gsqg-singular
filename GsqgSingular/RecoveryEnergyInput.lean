/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.RecoveryEnergyScale

@[expose] public section

/-!
# Explicit inputs for a moving comparison profile

The fields contain only time intervals, functions and open sets. Every
geometric or analytic estimate used for recovery is listed separately.
-/

noncomputable section
open Set MeasureTheory Filter
open scoped Real ContDiff Topology
namespace GsqgSingular.RecoveryEnergy
open Scales LayerScale FrameChain SmoothStability SmoothLimit FiniteHistory
open Schauder (Window)
open TrialUpdate

open GlobalEnergy UniformDecay

/-- One collection of comparison profiles on a finite physical prefix.
The value of G on piece N+1 is needed only at time zero. -/
structure Division where
  N : ℕ
  τ : ℕ → ℝ
  ℓ : ℕ → ℝ
  G : ℕ → Path
  r : ℕ → Path
  U : ℝ → ℕ → Set Point

variable {α b c C first B S m β k D : ℝ} {i n : ℕ} {Ω : ℕ → Window}

def span (y : ℕ → Stage b) (first : ℝ) (s : ℝ) (j : ℕ) : ℝ :=
  width b first (lengths y) j s

def turn (y : ℕ → Stage b) (j : ℕ) (s : ℝ) : Cut.Rotation :=
  MovingFrame.transpose (TrialUpdate.axis y j s)

def lengthAt (α first : ℝ) (y : ℕ → Stage b) (i : ℕ) (s : ℝ) : ℝ :=
  cutLength α b i (span y first s (i+1))

def Division.regular (P : Division) (S : ℝ) : Prop :=
  Divided P.N S P.τ P.ℓ ∧
  (∀ l < P.N+1, FiniteTime.ClassicalPath (P.ℓ l) (P.G l) (time (P.ℓ l) (P.G l))) ∧
  (∀ l < P.N+1, P.G (l+1) 0 = P.G l (P.ℓ l)) ∧
  (∀ l < P.N+1, ∀ t ∈ Icc 0 (P.ℓ l), FinReg 6 (P.r l t)) ∧
  ∀ l < P.N+1, ∀ v : Word, v.length ≤ 6 →
    ContinuousOn (Function.uncurry (FiniteTime.trajectory v (P.r l))) (Icc 0 (P.ℓ l) ×ˢ cell)

def Division.separated (P : Division) (hα : 1 < α) (hu : α < 2)
    (B S : ℝ) (n : ℕ) (z : Trials Ω α b first c C) (y : ℕ → Stage b) (i : ℕ) : Prop :=
  let j := i+1
  let q := strip hα hu.le B (T_pos b) n z
  let d := span y first
  (∀ s ∈ Icc 0 S, ∀ k < j, d s j ≤ d s k / 4) ∧
  (∀ s ∈ Icc 0 S, ∀ k < j, EqOn (q k s) (fun _ => 1) (P.U s k)) ∧
  (∀ l < P.N+1, ∀ t ∈ Ioo 0 (P.ℓ l), ∀ k < j, ∀ x ∈
    tsupport (q j (t+P.τ l)) ∪ tsupport (P.G l t),
      ∀ x' ∉ P.U (t+P.τ l) k, d (t+P.τ l) k / 10 ≤ PV.radius (x'-x)) ∧
  (∀ s ∈ Icc 0 S, IsOpen (P.U s j)) ∧
  (∀ l < P.N+1, ∀ t ∈ Ioo 0 (P.ℓ l),
    EqOn (q j (t+P.τ l)) (P.G l t) (P.U (t+P.τ l) j)) ∧
  (∀ s ∈ Icc 0 S, ∀ x ∉ P.U s j, ∀ x' ∈ tsupport (TrialYoung.younger hα hu.le B n z j s),
    d s j / 4 ≤ PV.radius (x'-x))

/-- The actual physical velocity, with just the short kernel of the
distinguished strip replaced by that of the comparison profile. -/
def Division.equation (P : Division) (hα : 1 < α) (hu : α < 2)
    (B : ℝ) (n : ℕ) (z : Trials Ω α b first c C) (y : ℕ → Stage b) (i : ℕ) : Prop :=
  let j := i+1
  let q := strip hα hu.le B (T_pos b) n z j
  let u := Clock.physicalVelocity hα hu.le B (datum n z)
  let a := Schauder.amplitude z j
  ∀ l < P.N+1, ∀ t ∈ Ioo 0 (P.ℓ l), ∀ x,
    let s := t + P.τ l
    let K := PV.Convolution.squareVelocity α (lengthAt α first y i s) (turn y j s)
    time (P.ℓ l) (P.G l) t x + fderiv ℝ (P.G l t) x
      ((u s - a • K (q s) + a • K (P.G l t)) x) = P.r l t x

def Division.bounds (P : Division) (m β : ℝ) (z : Trials Ω α b first c C)
    (y : ℕ → Stage b) (i : ℕ) : Prop :=
  let j := i+1
  let d := fun l t => span y first (t+P.τ l) j
  let M := Q b j ^ m
  (∀ l < P.N+1, ∀ t ∈ Icc 0 (P.ℓ l), SupBound (d l t) 7 (P.G l t) (Q b j ^ β)) ∧
  SupBound (w b i) 6 ((Schauder.profile z j).val - P.G 0 0) (Real.exp (-80 * M)) ∧
  ∀ l < P.N+1, ∀ t ∈ Icc 0 (P.ℓ l), SupBound (d l t) 6 (P.r l t) (Real.exp (-80 * M))

def central (α b : ℝ) (i : ℕ) : Set Point :=
  GlobalEnergy.box (2 * Real.exp (α / 100 * √(L b i)))

/-- Accuracy at the center is required for G and W alone.
The pullback of the true layer does not occur in this input. -/
def Division.glue (P : Division) (α first m : ℝ) (y : ℕ → Stage b)
    (i : ℕ) (W : Path) : Prop :=
  ∀ l < P.N+1, ∀ t ∈ Icc 0 (P.ℓ l),
    let s := t + P.τ l
    let δ := span y first s (i+1)
    let O := MovingFrame.rotation (TrialUpdate.axis y (i+1) s)
    ∀ v : Word, v.length ≤ 4 → ∀ x ∈ central α b i,
      |GlobalEnergy.jet 1 v (frame δ O (P.G l t) - W s) x| ≤
        Real.exp (-100 * Q b (i+1) ^ m)

def Comparison (hα : 1 < α) (hu : α < 2) (B S k m β : ℝ) (n : ℕ)
    (z : Trials Ω α b first c C) (y : ℕ → Stage b) (i : ℕ)
    (W : Path) (P : Division) : Prop :=
  P.regular S ∧ P.separated hα hu B S n z y i ∧ P.equation hα hu B n z y i ∧
  P.bounds m β z y i ∧ P.glue α first m y i W ∧
  (∀ s ∈ Icc 0 S, ContDiff ℝ (4:ℕ) (W s)) ∧
  (∀ s ∈ Icc 0 S, ∀ x ∈ TrialGap.test, W s x = 0) ∧
  (∀ s ∈ Icc 0 S, |stretch y i s| ≤ k * H b (i+1))

/-- Strict estimates for the actual layer at time s.
The first two bounds use different derivative conventions. -/
def Improved (α b D m : ℝ) (i : ℕ) (δ : ℝ) (e : Point) (q W : Field) : Prop :=
  JetMargin δ q (Q b (i+1) ^ D) ∧
  (∀ v : Word, v.length ≤ 4 → ∀ x ∈ central α b i,
    |GlobalEnergy.jet 1 v (frame δ (MovingFrame.rotation e) q - W) x| ≤
      Real.exp (-19 * Q b (i+1) ^ m)) ∧
  discrepancy δ e q W (testRadius α b i) < Real.exp (-(Q b (i+1) ^ m)) / 2 ∧
  (∫ x in TrialGap.test, q (TrialGap.axes e δ x)^2) < 1/16

end GsqgSingular.RecoveryEnergy

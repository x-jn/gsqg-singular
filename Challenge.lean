/- Adapted from Jianuo Xu, x-jn/gsqg-blowup, Gsqg/Spec.lean,
   commit 5315524442723829cee65b04dccfa85617ac1f0a. CC BY 4.0. -/
module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Topology.UniformSpace.UniformConvergence
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

@[expose] public section

/-!
# Specifications for the periodic singular gSQG equation

This comparison file uses Mathlib alone. Its open bodies allow the
Comparator to state the challenge independently of every proof.
The proof library never imports this module.

Start with `main` or `prescribed` for existence. The theorem `witnesses`
unpacks the solution, conservation and nonextension assertions.
For the full terminal statement read `quantitative_breakdown`. Its
quantifiers refer to a single solution throughout. The scalar on the
open lifespan agrees with the closed solution before the last face.
There is no claim about continuation in the lower regularity class.

The spatial plane is the periodic lift. A lattice point represents
the origin on the torus. The norm on pairs is the maximum norm. The
powers of the Fourier radius use the Euclidean norm explicitly.
-/

noncomputable section
open MeasureTheory Set
open scoped ContDiff ENNReal
namespace GsqgSingular

/-- Spatial coordinates on the lift. -/
abbrev Point := ℝ × ℝ

/-- Fourier frequency, an ordered pair of integers. -/
abbrev Mode := ℤ × ℤ

/-- Real scalar on the lift. -/
abbrev Field := Point → ℝ

/-- Time-dependent real scalar. -/
abbrev Path := ℝ → Field

/-- Time-dependent two-component real velocity. -/
abbrev Velocity := ℝ → Point → Point

/-- The period lattice, parametrized by integer pairs. -/
def lattice (k : Mode) : Point := (2 * Real.pi * k.1, 2 * Real.pi * k.2)

/-- The closed square [−π, π]² used for spatial integration. -/
def cell : Set Point := Icc (-Real.pi, -Real.pi) (Real.pi, Real.pi)

/-- Invariance under each period vector. -/
def Periodic {E : Type*} (f : Point → E) : Prop :=
  ∀ x k, f (x + lattice k) = f x

/-- All real derivatives are continuous and the scalar is periodic. -/
def SmoothPeriodic (f : Field) : Prop := ContDiff ℝ ∞ f ∧ Periodic f

/-- Integral over one cell divided by its area. -/
def mean (f : Field) : ℝ := ((2 * Real.pi) ^ 2)⁻¹ * ∫ x in cell, f x

/-- Normalized coefficient against exp(−i k ⋅ x). -/
def fourier (f : Field) (k : Mode) : ℂ :=
  (((2 * Real.pi) ^ 2)⁻¹ : ℝ) •
    ∫ x in cell, (f x : ℂ) * Complex.exp
      (-Complex.I * (((k.1 : ℝ) * x.1 + (k.2 : ℝ) * x.2 : ℝ) : ℂ))

/-- Symbol of the scalar potential, with zero frequency set to zero. -/
def symbol (α : ℝ) (k : Mode) : ℝ :=
  if k = 0 then 0 else ((k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2) ^ (-1 + α / 2)

/-- The two real components have Fourier coefficients i Jk m(k) θ̂(k). -/
def VelocityLaw (α : ℝ) (f : Field) (v : Point → Point) : Prop :=
  ∀ k : Mode,
    fourier (fun x => (v x).1) k = -(k.2 : ℂ) * Complex.I * symbol α k * fourier f k ∧
    fourier (fun x => (v x).2) k = (k.1 : ℂ) * Complex.I * symbol α k * fourier f k

/-- Closed smooth solutions, including the one-sided time equations.
The values of the total functions off the time interval are irrelevant. -/
structure Solves (α : ℝ) (f : Field) (S : ℝ) (θ : Path) (u : Velocity) : Prop where
  positive : 0 < S
  initial : θ 0 = f
  smooth : ContDiffOn ℝ ∞ (Function.uncurry θ) (Icc 0 S ×ˢ (univ : Set Point))
  velocitySmooth : ContDiffOn ℝ ∞ (Function.uncurry u) (Icc 0 S ×ˢ (univ : Set Point))
  periodic : ∀ t ∈ Icc 0 S, Periodic (θ t)
  velocityPeriodic : ∀ t ∈ Icc 0 S, Periodic (u t)
  law : ∀ t ∈ Icc 0 S, VelocityLaw α (θ t) (u t)
  transport : ∀ t ∈ Icc 0 S, ∀ x,
    HasDerivWithinAt (fun r => θ r x) (-(fderiv ℝ (θ t) x (u t x))) (Icc 0 S) t

/-- A smooth pair with the given initial value exists on the closed interval. -/
def ExistsThrough (α : ℝ) (f : Field) (S : ℝ) : Prop := ∃ θ u, Solves α f S θ u

/-- Supremum of the lengths of all smooth closed solutions. -/
def lifetime (α : ℝ) (f : Field) : ℝ≥0∞ :=
  ⨆ S : ℝ, ⨆ (_ : ExistsThrough α f S), ENNReal.ofReal S

/-- Includes strict extension through each regular endpoint and uniqueness
of the scalar and the associated velocity on every common interval. -/
structure Maximal (α : ℝ) (f : Field) (θ : Path) (u : Velocity) : Prop where
  positive : 0 < lifetime α f
  solves : ∀ S : ℝ, 0 < S → ENNReal.ofReal S < lifetime α f → Solves α f S θ u
  extendible : ∀ S : ℝ, ExistsThrough α f S → ENNReal.ofReal S < lifetime α f
  unique : ∀ S ψ v, Solves α f S ψ v →
    EqOn ψ θ (Icc 0 S) ∧ EqOn v u (Icc 0 S)

/-- Extended positive Wiener seminorm with weight |k|^α for k ≠ 0. -/
def wiener (α : ℝ) (f : Field) : ℝ≥0∞ :=
  ∑' k : Mode, ENNReal.ofReal
    (if k = 0 then 0 else ((k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2) ^ (α / 2) * ‖fourier f k‖)

/-- The extended Lebesgue integral of the Wiener seminorm is infinite. -/
def Diverges (α : ℝ) (θ : Path) (T : ℝ) : Prop :=
  (∫⁻ t in Ico 0 T, wiener α (θ t)) = ⊤

/-- Positive maximal smooth lifespan, uniqueness and necessary divergence at finite lifespan. -/
def LocalTheory (α : ℝ) : Prop :=
  ∀ f, SmoothPeriodic f → ∃ θ u, Maximal α f θ u ∧
    ∀ T : ℝ, lifetime α f = ENNReal.ofReal T → Diverges α θ T

/-- A smooth real periodic datum with zero spatial mean. -/
structure Datum (f : Field) : Prop where
  regular : SmoothPeriodic f
  mean_zero : mean f = 0

/-- The maximal smooth time is exactly T, positive and finite, with a divergent integral. -/
def BlowupAt (α T : ℝ) (f : Field) : Prop :=
  Datum f ∧ 0 < T ∧ lifetime α f = ENNReal.ofReal T ∧
    ∃ θ u, Maximal α f θ u ∧ Diverges α θ T

/-- Existence of a datum with finite positive maximal smooth lifespan at α. -/
def AtExponent (α : ℝ) : Prop := ∃ (f : Field) (T : ℝ), BlowupAt α T f

/-- Existence at some real exponent strictly between SQG and the stationary endpoint. -/
def FirstExponent : Prop := ∃ α : ℝ, 1 < α ∧ α < 2 ∧ AtExponent α

/-- Existence for every exponent in the open interval, allowing the datum to depend on α. -/
def MainStatement : Prop := ∀ α : ℝ, 1 < α → α < 2 → AtExponent α

/-- The time T can be chosen before the initial datum. -/
def PrescribedStatement : Prop :=
  ∀ α : ℝ, 1 < α → α < 2 → ∀ T : ℝ, 0 < T → ∃ f : Field, BlowupAt α T f

/-- Lebesgue integrability on a period cell, including both velocity components. -/
def FiniteEnergy (θ : Path) (u : Velocity) (t : ℝ) : Prop :=
  IntegrableOn (fun x => θ t x ^ 2) cell ∧
  IntegrableOn (fun x => (u t x).1 ^ 2 + (u t x).2 ^ 2) cell

open Filter Real
open scoped Topology

variable {α T : ℝ} {f : Field}

/-- Maximal smooth solutions for arbitrary smooth periodic data. -/
theorem localTheory (hα : 1 < α) (hu : α ≤ 2) : LocalTheory α := by
  sorry

/-- Every regular endpoint of a smooth solution admits a strict smooth extension. -/
theorem through_iff (hα : 1 < α) (hu : α ≤ 2) (hf : SmoothPeriodic f) (hT : 0 < T) :
    ExistsThrough α f T ↔ ENNReal.ofReal T < lifetime α f := by
  sorry

/-- For admissible data, finite lifespan is equivalent to breakdown at some time. -/
theorem finite_iff (hα : 1 < α) (hu : α ≤ 2) (hf : Datum f) :
    (∃ T, BlowupAt α T f) ↔ lifetime α f ≠ ⊤ := by
  sorry

/-- Kinetic energy is finite. The scalar distribution, range and Hamiltonian are constant. -/
theorem smooth_dynamics (ha : 1 < α) (hu : α ≤ 2) (hf : Datum f) :
    ∃ (θ : Path) (u : Velocity) (E : ℝ), Maximal α f θ u ∧
    (∀ T : ℝ, lifetime α f = ENNReal.ofReal T → Diverges α θ T) ∧
    HasSum (fun k => 1/2 * (symbol α k * ‖fourier f k‖ ^ 2)) E ∧
    ∀ t : ℝ, 0 ≤ t → ENNReal.ofReal t < lifetime α f →
      FiniteEnergy θ u t ∧ mean (θ t) = 0 ∧
      mean (fun x => θ t x ^ 2) = mean (fun x => f x ^ 2) ∧
      Measure.map (θ t) (volume.restrict cell) = Measure.map f (volume.restrict cell) ∧
      Set.range (θ t) = Set.range f ∧
      HasSum (fun k => 1/2 * (symbol α k * ‖fourier (θ t) k‖ ^ 2)) E := by
  sorry

/-- For an explicit sum of two waves the mean squared speed initially increases quadratically. -/
theorem speed_gain (ha : 1 < α) (hu : α < 2) :
    let f : Field := fun x => Real.cos x.1 + Real.cos (x.1 + x.2)
    Datum f ∧ ∃ (θ : Path) (u : Velocity) (c ε : ℝ),
      Maximal α f θ u ∧ 0 < c ∧ 0 < ε ∧ ENNReal.ofReal ε < lifetime α f ∧
      Tendsto (fun t =>
        (mean (fun x => (u t x).1 ^ 2 + (u t x).2 ^ 2) -
          mean (fun x => (u 0 x).1 ^ 2 + (u 0 x).2 ^ 2)) / t ^ 2) (𝓝[>] 0) (𝓝 c) ∧
      ∀ t ∈ Ioo 0 ε,
        mean (fun x => (u 0 x).1 ^ 2 + (u 0 x).2 ^ 2) <
          mean (fun x => (u t x).1 ^ 2 + (u t x).2 ^ 2) := by
  sorry

/-- Quantitative necessary conditions and nonextension even of the scalar alone. -/
theorem finite_cost (ha : 1 < α) (hu : α < 2) (hf : Datum f)
    (hT : lifetime α f = ENNReal.ofReal T) :
    0 < T ∧ ¬ ExistsThrough α f T ∧ BlowupAt α T f ∧
    ∀ (θ : Path) (u : Velocity), Maximal α f θ u →
      Diverges α θ T ∧
      (¬∃ ψ : Path,
        ContDiffOn ℝ ∞ ψ.uncurry (Icc 0 T ×ˢ (univ : Set Point)) ∧ EqOn ψ θ (Ico 0 T)) ∧
      (∀ t ∈ Ico 0 T, wiener α (θ t) ≠ ⊤) ∧
      (∀ p : ℝ, p < 2/(1+α) → ∀ s ∈ Ico 0 T,
        ∃ t ∈ Ioo s T, p < (T-t)*(wiener α (θ t)).toReal) ∧
      ∃ C : ℝ, ∀ t ∈ Ioo 0 T,
        IntervalIntegrable (fun r => (wiener α (θ r)).toReal) volume 0 t ∧
        log (1/(T-t)) ≤ C + ((1+α)/2)*∫ r in (0:ℝ)..t, (wiener α (θ r)).toReal := by
  sorry

/-- Scaling the amplitude by T/P changes the blowup time from T to P. -/
theorem BlowupAt.rescale {α T P : ℝ} {f : Field} (h : BlowupAt α T f) (hp : 0 < P) :
    BlowupAt α P ((T / P) • f) := by
  sorry

/-- Prescribing the time is equivalent to the existence theorem. -/
theorem prescribed_iff_main : PrescribedStatement ↔ MainStatement := by
  sorry

/-- The stationary endpoint excludes finite maximal smooth lifespan. -/
theorem no_blowup_two : ¬ AtExponent 2 := by
  sorry

/-- Mean of the squared Euclidean speed, with the normalized torus measure. -/
def speedSqMean (v : Point → Point) : ℝ := mean fun x => (v x).1 ^ 2 + (v x).2 ^ 2

/-- All estimates concern the same datum, scalar and velocity.
Time intervals in the uniqueness assertion include every regular endpoint. -/
def WitnessAt (α T : ℝ) : Prop :=
  ∃ (f : Field) (θ : Path) (u : Velocity) (E M : ℝ),
    Datum f ∧ Function.Even f ∧ θ 0 = f ∧
    0 < T ∧ lifetime α f = ENNReal.ofReal T ∧
    Maximal α f θ u ∧ ¬ ExistsThrough α f T ∧ Diverges α θ T ∧
    (¬ ∃ ψ : Path, ContDiffOn ℝ ∞ ψ.uncurry (Icc 0 T ×ˢ (univ : Set Point)) ∧
      EqOn ψ θ (Ico 0 T)) ∧
    (∀ S ∈ Ioo 0 T, Solves α f S θ u) ∧
    (∀ S ∈ Ico 0 T,
      ContDiffOn ℝ ∞ θ.uncurry (Icc 0 S ×ˢ (univ : Set Point)) ∧
      ContDiffOn ℝ ∞ u.uncurry (Icc 0 S ×ˢ (univ : Set Point))) ∧
    (∀ S ψ v, Solves α f S ψ v → S < T ∧ EqOn ψ θ (Icc 0 S) ∧ EqOn v u (Icc 0 S)) ∧
    BddAbove ((fun t => speedSqMean (u t)) '' Ico 0 T) ∧
    HasSum (fun k => 1/(Nat.cast 2 : ℝ) * (symbol α k * ‖fourier f k‖ ^ 2)) E ∧
    ∀ t ∈ Ico 0 T,
      Function.Even (θ t) ∧ Function.Odd (u t) ∧
      (∀ x, ‖u t x‖ ≤ M) ∧ speedSqMean (u t) ≤ (Nat.cast 2 : ℝ) * M ^ 2 ∧
      FiniteEnergy θ u t ∧ mean (θ t) = 0 ∧
      mean (fun x => θ t x ^ 2) = mean (fun x => f x ^ 2) ∧
      Measure.map (θ t) (volume.restrict cell) = Measure.map f (volume.restrict cell) ∧
      Set.range (θ t) = Set.range f ∧
      (∀ p : ℝ, 0 ≤ p → IntegrableOn (fun x => |θ t x| ^ p) cell ∧
        mean (fun x => |θ t x| ^ p) = mean (fun x => |f x| ^ p)) ∧
      HasSum (fun k => 1/(Nat.cast 2 : ℝ) * (symbol α k * ‖fourier (θ t) k‖ ^ 2)) E

open Set MeasureTheory Filter
open scoped ContDiff ENNReal NNReal Topology

/-- The negative of the physical scalar curl at the spatial origin. -/
def curlAtPeak (u : Velocity) (t : ℝ) : ℝ :=
  (fderiv ℝ (u t) 0 (0,1)).1 - (fderiv ℝ (u t) 0 (1,0)).2

/-- Orders are computed in the original time variable. The upper and lower
orders are nonzero, and the limit of the product forces eventual positivity. -/
def CurlLaws (T : ℝ) (u : Velocity) : Prop :=
  let Z := curlAtPeak u
  let g := fun t => Real.log (Z t) / Real.log (T-t)⁻¹
  let h := fun t => Real.log ((T-t)*Z t) / Real.sqrt (Real.log (T-t)⁻¹)
  Tendsto (fun t => (T-t)*Z t) (𝓝[<] T) atTop ∧
  liminf g (𝓝[<] T) = 1 ∧ limsup g (𝓝[<] T) = 25/16 ∧
  liminf h (𝓝[<] T) = 117/5 ∧
  (∀ p : ℝ, 0 < p →
    (IntegrableOn (fun t => |Z t| ^ p) (Ico 0 T) ↔ p < 16/25) ∧
    (IntegrableOn (fun t => ‖fderiv ℝ (u t) 0‖ ^ p) (Ico 0 T) ↔ p < 16/25)) ∧
  ∀ p : ℝ, 16/25 ≤ p → ∀ B : ℝ, ∃ y > 0,
    B < volume.real {t ∈ Ico 0 T | y < |Z t|} * y ^ p

/-- All conclusions below use the same periodic lifts, with the
terminal scalar denoted by z. Values of θ at and after T are immaterial. -/
def TerminalAtPeak (α T : ℝ) (f : Field) (θ : Path) (u : Velocity) (z : Field) : Prop :=
  (∀ t ∈ Ico 0 T, θ t 0 = f 0 ∧ (∀ x, x ∉ range lattice → θ t x < θ t 0) ∧
    ∀ n : ℕ, 0 < n → ∀ x ∈ range lattice, iteratedFDeriv ℝ n (θ t) x = 0) ∧
  z 0 = f 0 ∧ (∀ x, x ∉ range lattice → z x < z 0) ∧
  ContDiff ℝ 1 z ∧ Periodic z ∧ VelocityLaw α z (u T) ∧
  ContinuousOn u.uncurry (Icc 0 T ×ˢ (univ : Set Point)) ∧
  Periodic (u T) ∧ TendstoUniformly u (u T) (𝓝[<] T) ∧
  TendstoUniformly θ z (𝓝[<] T) ∧
  TendstoUniformly (fun t => fderiv ℝ (θ t)) (fderiv ℝ z) (𝓝[<] T) ∧
  (∀ x, HasDerivWithinAt (fun t => (if t < T then θ t else z) x)
    (-(fderiv ℝ z x (u T x))) (Iic T) T) ∧
  (¬ ∃ K > 0, ∃ r > 0, ∀ x : Point, ‖x‖ < r →
    ‖fderiv ℝ z x - fderiv ℝ z 0‖ ≤ K * ‖x‖ ^ (α-1)) ∧
  ∀ W ∈ 𝓝 (0 : Point), ∀ L : ℝ≥0, ¬ LipschitzOnWith L (u T) W

/-- One maximal trajectory, including the terminal scalar, pointwise curl laws,
conserved Hamiltonian E and a uniform bound M on both components of velocity. -/
def PointHistory (α T : ℝ) (f : Field) (θ : Path) (u : Velocity) (z : Field) (E M : ℝ) :
    Prop :=
    TerminalAtPeak α T f θ u z ∧ CurlLaws T u ∧
    Datum f ∧ Function.Even f ∧ θ 0 = f ∧
    0 < T ∧ lifetime α f = ENNReal.ofReal T ∧
    Maximal α f θ u ∧ ¬ ExistsThrough α f T ∧ Diverges α θ T ∧
    (¬ ∃ ψ : Path, ContDiffOn ℝ ∞ ψ.uncurry (Icc 0 T ×ˢ (univ : Set Point)) ∧
      EqOn ψ θ (Ico 0 T)) ∧
    (∀ S ∈ Ioo 0 T, Solves α f S θ u) ∧
    (∀ S ∈ Ico 0 T,
      ContDiffOn ℝ ∞ θ.uncurry (Icc 0 S ×ˢ (univ : Set Point)) ∧
      ContDiffOn ℝ ∞ u.uncurry (Icc 0 S ×ˢ (univ : Set Point))) ∧
    (∀ S ψ v, Solves α f S ψ v → S < T ∧ EqOn ψ θ (Icc 0 S) ∧ EqOn v u (Icc 0 S)) ∧
    BddAbove ((fun t => speedSqMean (u t)) '' Ico 0 T) ∧
    HasSum (fun k => 1/(Nat.cast 2 : ℝ) * (symbol α k * ‖fourier f k‖ ^ 2)) E ∧
    ∀ t ∈ Ico 0 T,
      Function.Even (θ t) ∧ Function.Odd (u t) ∧
      (∀ x, ‖u t x‖ ≤ M) ∧ speedSqMean (u t) ≤ (Nat.cast 2 : ℝ) * M ^ 2 ∧
      FiniteEnergy θ u t ∧ mean (θ t) = 0 ∧
      mean (fun x => θ t x ^ 2) = mean (fun x => f x ^ 2) ∧
      Measure.map (θ t) (volume.restrict cell) = Measure.map f (volume.restrict cell) ∧
      Set.range (θ t) = Set.range f ∧
      (∀ p : ℝ, 0 ≤ p → IntegrableOn (fun x => |θ t x| ^ p) cell ∧
        mean (fun x => |θ t x| ^ p) = mean (fun x => |f x| ^ p)) ∧
      HasSum (fun k => 1/(Nat.cast 2 : ℝ) * (symbol α k * ‖fourier (θ t) k‖ ^ 2)) E

/-- One smooth solution with prescribed finite lifetime, bounded speed,
a single flat maximum, terminal regularity loss and exact curl exponents. -/
def PointBreakdownAt (α T : ℝ) : Prop :=
  ∃ (f : Field) (θ : Path) (u : Velocity) (z : Field) (E M : ℝ),
    PointHistory α T f θ u z E M

/-- Joint continuity of the spatial derivatives away from the period lattice. -/
def SpatialJets (T : ℝ) (F : Path) (u : Velocity) : Prop :=
  ∀ m : ℕ, ContinuousOn (fun p : ℝ × Point => iteratedFDeriv ℝ m (F p.1) p.2)
    (Icc 0 T ×ˢ (range lattice)ᶜ) ∧
    ContinuousOn (fun p : ℝ × Point => iteratedFDeriv ℝ m (u p.1) p.2)
      (Icc 0 T ×ˢ (range lattice)ᶜ)

/-- Continuity up to the terminal time for every spatial derivative,
locally away from the unique singular point on the quotient. -/
def SpatialBreakdownAt (α T : ℝ) : Prop :=
  ∃ (f : Field) (θ : Path) (u : Velocity) (z : Field) (E M : ℝ),
    PointHistory α T f θ u z E M ∧
    let F := fun t => if t < T then θ t else z
    (∀ t ∈ Icc 0 T, ∀ x ∉ range lattice,
      ContDiffAt ℝ ∞ (F t) x ∧ ContDiffAt ℝ ∞ (u t) x) ∧
    SpatialJets T F u

namespace ClosedTrace

variable {E : Type*} [NormedAddCommGroup E] {F : ℝ → Point → E}

/-- Continuity in time for the topology of uniform convergence in space. -/
def ContinuousSlices (T : ℝ) (F : ℝ → Point → E) : Prop :=
  ∀ t ∈ Icc 0 T, TendstoUniformly F (F t) (𝓝[Icc 0 T] t)

/-- Uniform bounds and continuity in the norm on the whole plane. -/
def Holder (T γ : ℝ) (F : Velocity) : Prop :=
  ContinuousSlices T F ∧
  (∃ C > 0, ∀ t ∈ Icc 0 T, ∀ x y, dist (F t x) (F t y) ≤ C * dist x y ^ γ) ∧
  ∀ s ∈ Icc 0 T, ∀ δ : ℝ, 0 < δ → ∀ᶠ t in 𝓝[Icc 0 T] s, ∀ x y,
    dist (F t x - F s x) (F t y - F s y) ≤ δ * dist x y ^ γ

/-- Sobolev continuity written using integrals and periodic test functions.
The time argument runs through both closed endpoints. -/
def SobolevPath (T p : ℝ) (u : Velocity) : Prop :=
  ∀ t ∈ Icc 0 T,
    (∀ φ : Field, SmoothPeriodic φ → ∀ L : Point →L[ℝ] ℝ, ∀ e : Point,
      let F := fun x => φ x * L (fderiv ℝ (u t) x e) + L (u t x) * fderiv ℝ φ x e
      IntegrableOn F cell ∧ (∫ x in cell, F x) = 0) ∧
    IntegrableOn (fun x => ‖u t x‖ ^ p) cell ∧
    IntegrableOn (fun x => ‖fderiv ℝ (u t) x‖ ^ p) cell ∧
    (∀ s ∈ Icc 0 T,
      IntegrableOn (fun x => ‖u s x - u t x‖ ^ p) cell ∧
      IntegrableOn (fun x => ‖fderiv ℝ (u s) x - fderiv ℝ (u t) x‖ ^ p) cell) ∧
    Tendsto (fun s => ∫ x in cell, ‖u s x - u t x‖ ^ p) (𝓝[Icc 0 T] t) (𝓝 0) ∧
    Tendsto (fun s => ∫ x in cell, ‖fderiv ℝ (u s) x - fderiv ℝ (u t) x‖ ^ p)
      (𝓝[Icc 0 T] t) (𝓝 0)

/-- Closed-interval spatial regularity and exact singular sets of both terminal fields.
The final two assertions on derivatives are local away from the lifted origin. -/
def Traces (α T : ℝ) (θ : Path) (u : Velocity) (z : Field) : Prop :=
  let F := fun t => if t < T then θ t else z
  ContinuousSlices T F ∧
  ContinuousSlices T (fun t => fderiv ℝ (F t)) ∧
  (∀ γ ∈ Ioo 0 (α-1), Holder T γ (fun t x =>
    (fderiv ℝ (F t) x (1,0),fderiv ℝ (F t) x (0,1)))) ∧
  (∀ γ ∈ Ioo (0:ℝ) 1, Holder T γ u) ∧
  (∀ p : ℝ, 0 < p → SobolevPath T p u) ∧
  (∀ x : Point,
    (ContDiffAt ℝ ∞ z x ↔ x ∉ range lattice) ∧
    (ContDiffAt ℝ ∞ (u T) x ↔ x ∉ range lattice)) ∧
  (∀ L : ℝ, ¬ ∀ᶠ x : Point in 𝓝[≠] 0, dist (u T x) (u T 0) ≤ L * dist x 0) ∧
  (¬ DifferentiableAt ℝ (u T) 0) ∧
  SpatialJets T F u

end ClosedTrace

/-- The regular and terminal times of a single solution. -/
def RegularBreakdownAt (α T : ℝ) : Prop :=
  ∃ (f : Field) (θ : Path) (u : Velocity) (z : Field) (E M : ℝ),
    PointHistory α T f θ u z E M ∧ ClosedTrace.Traces α T θ u z

/-- A continuously differentiable scalar and continuous velocity, including
one-sided transport at both ends of the closed interval. -/
structure ClassicalSolution (α : ℝ) (f : Field) (S : ℝ) (θ : Path) (u : Velocity) : Prop where
  positive : 0 < S
  initial : θ 0 = f
  regular : ContDiffOn ℝ 1 θ.uncurry (Icc 0 S ×ˢ (univ : Set Point))
  continuous : ContinuousOn u.uncurry (Icc 0 S ×ˢ (univ : Set Point))
  periodic : ∀ t ∈ Icc 0 S, Periodic (θ t)
  velocityPeriodic : ∀ t ∈ Icc 0 S, Periodic (u t)
  law : ∀ t ∈ Icc 0 S, VelocityLaw α (θ t) (u t)
  transport : ∀ t ∈ Icc 0 S, ∀ x,
    HasDerivWithinAt (fun r => θ r x) (-(fderiv ℝ (θ t) x (u t x))) (Icc 0 S) t

/-- Only the reference trajectory is required to be smooth. -/
def ClassicalUniqueness (α : ℝ) : Prop :=
  ∀ {S : ℝ} {f : Field} {θ ψ : Path} {u v : Velocity},
    Solves α f S θ u → ClassicalSolution α f S ψ v →
    EqOn ψ θ (Icc 0 S) ∧ EqOn v u (Icc 0 S)

/-- There is a unique classical pair up to and including T. At T its
velocity is not differentiable at the spatial origin. The nonextension
in PointHistory concerns the smooth scalar, even without requiring a
velocity in its proposed extension. -/
def ClassicalBreakdownAt (α T : ℝ) : Prop :=
  ∃ (f : Field) (θ : Path) (u : Velocity) (z : Field) (E M : ℝ),
    PointHistory α T f θ u z E M ∧ ClosedTrace.Traces α T θ u z ∧
    let F := fun t => if t < T then θ t else z
    ClassicalSolution α f T F u ∧
    (∀ S ψ v, ClassicalSolution α f S ψ v →
      EqOn ψ F (Icc 0 (min S T)) ∧ EqOn v u (Icc 0 (min S T))) ∧
    ∀ S ψ v, ClassicalSolution α f S ψ v → T ≤ S →
      ¬ DifferentiableAt ℝ (v T) 0

/-- The logarithmic normalizations are evaluated near the terminal
time or for large positive levels, where the arguments are positive. -/
def CurlEnvelopes (T : ℝ) (u : Velocity) : Prop :=
  let Z := curlAtPeak u
  let m := fun y => volume.real {t ∈ Ico 0 T | y < Z t}
  let G := fun τ : ℝ =>
    Real.log τ⁻¹ * Real.exp ((117/5) * Real.sqrt (Real.log τ⁻¹))
  0 < liminf (fun t => (T-t)*Z t / G (T-t)) (𝓝[<] T) ∧
  0 < limsup (fun t =>
    Real.exp (25/16 * Real.log (T-t) - 585/16 * Real.sqrt (Real.log (T-t)⁻¹)) * Z t)
      (𝓝[<] T) ∧
  0 < liminf (fun y => m y * y / G y⁻¹) atTop ∧
  0 < limsup (fun y =>
    m y * Real.exp (16/25 * Real.log y - 468/25 * Real.sqrt (Real.log y))) atTop

/-- Slopes of one-point increments on the lift above a length cutoff. -/
def slopes (E : Set ℝ) (u : Velocity) (r : ℝ) : Set ℝ :=
  {d | ∃ t ∈ E, ∃ x : Point, r ≤ ‖x‖ ∧ d = 1 + dist (u t x) (u t 0) / ‖x‖}

/-- Sharp double-logarithmic orders for the velocity at the peak and its
maximal secant slope above each spatial cutoff. Time sets include the last face. -/
def IncrementOrders (T : ℝ) (u : Velocity) : Prop :=
  let D := fun t (x : Point) =>
    Real.log (1 + dist (u t x) (u t 0)/‖x‖) / (Real.log (-Real.log ‖x‖))^2
  limsup (D T) (𝓝[≠] (0:Point)) = (25/12:ℝ)^2 ∧
  (∀ a > (25/12:ℝ)^2, ∀ᶠ x : Point in 𝓝[≠] 0, ∀ t ∈ Icc 0 T, D t x ≤ a) ∧
  ∀ E : Set ℝ, T ∈ E → E ⊆ Icc 0 T →
    let R := fun r => Real.log (sSup (slopes E u r)) / (Real.log (-Real.log r))^2
    (∀ r > 0, (slopes E u r).Nonempty ∧ BddAbove (slopes E u r)) ∧
    liminf R (𝓝[>] (0:ℝ)) = 25/9 ∧ limsup R (𝓝[>] (0:ℝ)) = (25/12:ℝ)^2

/-- A single solution, including a classical terminal face, the spatial
increment laws and the four temporal envelopes. -/
def QuantitativeBreakdownAt (α T : ℝ) : Prop :=
  ∃ (f : Field) (θ : Path) (u : Velocity) (z : Field) (E M : ℝ),
    PointHistory α T f θ u z E M ∧ ClosedTrace.Traces α T θ u z ∧
    CurlEnvelopes T u ∧ IncrementOrders T u ∧
    let F := fun t => if t < T then θ t else z
    ClassicalSolution α f T F u ∧
    (∀ S ψ v, ClassicalSolution α f S ψ v →
      EqOn ψ F (Icc 0 (min S T)) ∧ EqOn v u (Icc 0 (min S T))) ∧
    ∀ t ∈ Icc 0 T,
      FiniteEnergy F u t ∧ mean (F t) = 0 ∧
      Measure.map (F t) (volume.restrict cell) = Measure.map f (volume.restrict cell) ∧
      (∀ p : ℝ, 0 ≤ p → IntegrableOn (fun x => |F t x| ^ p) cell ∧
        mean (fun x => |F t x| ^ p) = mean (fun x => |f x| ^ p)) ∧
      HasSum (fun k => 1/(Nat.cast 2 : ℝ) * (symbol α k * ‖fourier (F t) k‖ ^ 2)) E

/-- Comparison of a smooth solution with a classical pair with continuous velocity. -/
theorem classical_uniqueness {α : ℝ} (ha : 1 < α) (hu : α ≤ 2) :
    ClassicalUniqueness α := by
  sorry

/-- A prescribed terminal face and loss of velocity differentiability for every competitor. -/
theorem classical_breakdown (α : ℝ) (ha : 1 < α) (hu : α < 2) (T : ℝ) (hp : 0 < T) :
    ClassicalBreakdownAt α T := by
  sorry

/-- All terminal regularity, conservation, time envelopes and increment orders on one pair. -/
theorem quantitative_breakdown (α : ℝ) (ha : 1 < α) (hu : α < 2) (T : ℝ) (hp : 0 < T) :
    QuantitativeBreakdownAt α T := by
  sorry

/-- Hölder regularity below the critical exponents and velocity derivatives in all finite Lᵖ, p ≥ 1. -/
theorem regular_breakdown (α : ℝ) (ha : 1 < α) (hu : α < 2) (T : ℝ) (hp : 0 < T) :
    RegularBreakdownAt α T := by
  sorry

/-- Spatial regularity through the terminal face off one torus point. -/
theorem spatial_breakdown (α : ℝ) (ha : 1 < α) (hu : α < 2) (T : ℝ) (hp : 0 < T) : SpatialBreakdownAt α T := by
  sorry

/-- The same solution has a flat peak and precise growth orders for its negative curl. -/
theorem point_breakdown (α : ℝ) (ha : 1 < α) (hu : α < 2) (T : ℝ) (hp : 0 < T) : PointBreakdownAt α T := by
  sorry

/-- The unforced periodic equation has smooth data of finite lifespan for all 1 < α < 2. -/
theorem main : MainStatement := by
  sorry

/-- At every such α, every positive real time occurs as a smooth lifespan. -/
theorem prescribed : PrescribedStatement := by
  sorry

/-- Joint smoothness on all shorter intervals, nonextension, bounded speed and invariants. -/
theorem witnesses (α : ℝ) (ha : 1 < α) (hu : α < 2) (T : ℝ) (hp : 0 < T) : WitnessAt α T := by
  sorry

/-- A concrete exponent in the singular range. -/
theorem three_halves : AtExponent (3/2) := by
  sorry

/-- Existence at an exponent strictly greater than one and less than two. -/
theorem first_exponent : FirstExponent := by
  sorry

end GsqgSingular

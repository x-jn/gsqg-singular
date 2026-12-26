/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.OrbitWitness

@[expose] public section

/-! # A pointwise statement for the periodic equation -/

noncomputable section
namespace GsqgSingular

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

def IncrementOrders (T : ℝ) (u : Velocity) : Prop :=
  let D := fun t (x : Point) =>
    Real.log (1 + dist (u t x) (u t 0)/‖x‖) / (Real.log (-Real.log ‖x‖))^2
  limsup (D T) (𝓝[≠] (0:Point)) = (25/12:ℝ)^2 ∧
  (∀ a > (25/12:ℝ)^2, ∀ᶠ x : Point in 𝓝[≠] 0, ∀ t ∈ Icc 0 T, D t x ≤ a) ∧
  ∀ E : Set ℝ, T ∈ E → E ⊆ Icc 0 T →
    let R := fun r => Real.log (sSup (slopes E u r)) / (Real.log (-Real.log r))^2
    (∀ r > 0, (slopes E u r).Nonempty ∧ BddAbove (slopes E u r)) ∧
    liminf R (𝓝[>] (0:ℝ)) = 25/9 ∧ limsup R (𝓝[>] (0:ℝ)) = (25/12:ℝ)^2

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

end GsqgSingular

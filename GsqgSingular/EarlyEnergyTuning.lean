/- Jianuo Xu, CC BY 4.0. -/
module

public import GsqgSingular.EarlyEnergyExterior
public import GsqgSingular.EarlyEnergyTail

@[expose] public section

/-!
# A common threshold for the early estimate

The order and constants in the physical field bounds are chosen
independently of the parent size and the moving frame. The estimates
used in the energy bootstrap are uniform over all terminal times in the
prescribed interval.
-/

noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology
namespace GsqgSingular.EarlyEnergy
open StripTimes PacketBudget
open EarlyKernel (cost cost_pos)

structure Tuning where
  α : ℝ
  c : ℝ
  C : ℝ
  B : ℝ
  V : ℝ
  G : ℝ
  D : ℝ
  L : ℝ
  m : ℕ
  lower : 1 < α
  upper : α < 2
  decay : 0 < c
  mass : 1 ≤ C
  growth : 0 ≤ G
  slow : 1 ≤ D
  cut : 0 ≤ L
  order : 6 ≤ m

namespace Tuning

variable (p : Tuning)

def A (l : ℝ) := exp (p.G*l)
def M (l : ℝ) := PacketBudget.mass p.C l
def d (l : ℝ) := radius p.α 20 l
def R (l : ℝ) := radius p.α 40 l
def δ (l : ℝ) := threshold p.c l
def B₀ (l : ℝ) := oldRate p.α p.B l
def Y (l : ℝ) := traceRate p.c p.V l
def Y₁ (l : ℝ) := traceRate p.c (p.V+1) l
def lin := modes p.m * linearFactor p.m (cost p.α) p.L p.D
def quad := modes p.m * quadraticFactor p.m (cost p.α) p.L
def linear (l : ℝ) := p.lin * q l ^ (-2:ℝ)
def quadratic (l : ℝ) := p.quad * p.A l ^ 3
def forcing (l : ℝ) := modes p.m * sourceCost p.α p.c (p.V+1) p.G l

theorem cost₀ : 0 ≤ cost p.α := (cost_pos p.lower).le
theorem slow₀ : 0 ≤ p.D := zero_le_one.trans p.slow
theorem lin₀ : 0 ≤ p.lin :=
  mul_nonneg (modes_nonneg _) (linearFactor_nonneg p.cost₀ p.cut p.slow₀ _)

theorem quad₀ : 0 ≤ p.quad :=
  mul_nonneg (modes_nonneg _) (quadraticFactor_nonneg p.cost₀ p.cut _)

theorem linear₀ (l : ℝ) : 0 ≤ p.linear l :=
  mul_nonneg p.lin₀ (Real.rpow_nonneg (q_pos _).le _)

theorem quadratic₀ (l : ℝ) : 0 ≤ p.quadratic l :=
  mul_nonneg p.quad₀ (pow_nonneg (exp_pos _).le _)

theorem forcing₀ (l : ℝ) : 0 ≤ p.forcing l :=
  mul_nonneg (modes_nonneg _) (sourceCost_pos _ _ _ _ _).le

theorem R₀ (l : ℝ) : 0 ≤ p.R l := (radius_pos _ _ _).le
theorem M₁ (l : ℝ) : 1 ≤ p.M l := mass_ge (zero_le_one.trans p.mass) _
theorem Y_le (l : ℝ) : p.Y l ≤ p.Y₁ l := by
  rw [Y,Y₁,trace_succ]
  exact le_mul_of_one_le_right (traceRate_pos _ _ _).le (q_ge_one _)

structure Ready (l : ℝ) : Prop where
  base : 0 ≤ l
  time : nextScale l^40 ≤ q l
  power : (l^2)^p.m ≤ q l
  size : (q l)^6 ≤ p.d l
  drift : ∀ ν : ℝ, ν ≤ q l ^ (-992:ℝ) →
    ν * (cost p.α * (2*p.D)) + p.B₀ l + p.Y l ≤ q l ^ (-990:ℝ)
  known : 2^p.m*(p.Y l*p.D) + 2^p.m*(p.Y l*p.D) ≤ p.Y₁ l
  trace : modes p.m * (p.A l^2 * (8*p.R l*p.Y₁ l^2)) ≤ p.δ l^2
  timeLin : ∀ T : ℝ, T ≤ nextScale l^40 → T * p.linear l ≤ 1/8
  timeQuad : ∀ T : ℝ, T ≤ q l → T * p.quadratic l * p.δ l ≤ 1/32
  timeSrc : ∀ T : ℝ, T ≤ q l → T * p.forcing l ≤ p.δ l / 4
  cap : 4*p.A l*p.δ l ≤ 1
  ordinary : 2*p.A l*p.δ l ≤ exp (-(p.c/2)*nextScale l)
  edge : 100000*p.M l ≤
    (edgeRadius p.α l - 2*p.d l)/(q l)^4/p.d l - (4*p.R l)/p.d l - 1

theorem ready : ∀ᶠ l : ℝ in atTop, p.Ready l := by
  filter_upwards [eventually_ge_atTop 0, time_majorant,
    budget_width p.lower p.upper p.m,
    drift_rate p.lower p.decay p.cost₀ p.slow₀ p.B p.V,
    force_rate p.c p.V p.D p.m,
    source_rate p.lower p.decay (p.V+1) p.G p.m,
    linear_budget _ p.lin₀,
    quadratic_budget p.decay p.quad₀ p.G, final_margin p.decay p.G,
    phase_budget p.lower p.mass]
    with l hl ht hw hd hf hs hL hQ hm he
  exact ⟨hl,ht,hw.1,hw.2,hd,hf,(trace_and_forcing le_rfl hs).1,hL,hQ,
    fun _ hT => (trace_and_forcing hT hs).2,hm.1,hm.2,he⟩

variable {p : Tuning} {l : ℝ}

theorem Ready.A₁ (h : p.Ready l) : 1 ≤ p.A l := Real.one_le_exp (mul_nonneg p.growth h.base)

theorem Ready.d₁ (h : p.Ready l) : 1 ≤ p.d l := (one_le_pow₀ (q_ge_one _)).trans h.size

structure ErrorReady (p : Tuning) (i : ℕ) (l : ℝ) : Prop where
  cost : errorFactor p.α p.D p.L i ≤ exp (1000*p.M l)
  width : boxSize p.α l ≤ exp (p.M l)
  order : 8*modes i ≤ exp (p.M l)

theorem error_ready (p : Tuning) (i : ℕ) : ∀ᶠ l : ℝ in atTop, p.ErrorReady i l := by
  filter_upwards [error_budget p.mass p.α p.D p.L i] with l h
  exact ⟨h.1,h.2.1,h.2.2⟩

end Tuning

end GsqgSingular.EarlyEnergy

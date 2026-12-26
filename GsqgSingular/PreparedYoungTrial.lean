/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.PreparedYoungScale
public import GsqgSingular.TrialSmall
public import GsqgSingular.ScalesUniform

@[expose] public section

/-!
# The prepared younger field of an actual finite trial

The same base threshold works for every index, every finite
truncation, every trial box, and every admissible frame family.
We allow any fixed late clock exponent and derivative order.
-/

noncomputable section
open Set Filter Real MeasureTheory
open scoped ContDiff Topology

namespace GsqgSingular.PreparedYoung
open StripTimes (q)
open PacketBudget (radius q_scales next_scales)
open PV.Convolution (green)
open EarlyKernel (outer Kd)
open TrialUpdate (Trials packetRate packetRate_bounds)

variable {α lo C A c l ρ T : ℝ} {m : ℕ}
variable {X : Type*} [TopologicalSpace X] {a : X → Path}

def Source (c l T : ℝ) (a : X → Path) : Prop :=
  TrialYoung.UniformL1 T a ∧
  ∀ x, ∀ t ∈ Icc 0 T,
    (∀ z : Point, a x t (-z) = a x t z) ∧ narrow (a x t) ∧
    confined (q l ^ 2) (a x t) ∧ size (a x t) ≤ sourceMass c l

/-- Exact agreement uses integrable kernels on the bands. -/
def Accurate (α d R : ℝ) (f : Field) : Prop :=
  ContDiff ℝ ∞ (potential α d f) ∧ ContDiff ℝ ∞ (velocity α d f) ∧
  (∀ z, potential α d f (-z) = potential α d f z) ∧
  (∀ z : Point, 1/2 ≤ |z.2| →
    Integrable (fun q => f q * (outer d * green α) (z-q)) ∧
    potential α d f z = (∫ q, f q * (outer d * green α) (z-q)) ∧
    (∀ i, Integrable (fun w => EarlyKernel.kdComp α d i w * (f (z-w) - f z))) ∧
    velocity α d f z = Kd α d f z) ∧
  (∀ z : Point, R ≤ |z.1| → potential α d f z = 0 ∧ velocity α d f z = 0) ∧
  (∀ (h : ℝ) (n : ℤ), DifferentiableOn ℂ (mode α d h f n) PeriodicYoung.domain)


theorem Source.accurate (hs : Source c l T a)
    (ha : 1 < α) (hb : α < 2) (hr : Room α lo C A c l m)
    (x : X) {t : ℝ} (ht : t ∈ Icc 0 T) :
    Accurate α (radius α 20 l) (radius α 25 l) (a x t) := by
  have hd : 1 ≤ radius α 20 l := le_trans (by norm_num) hr.2.1
  have hi := hs.1.1 x _ ht
  obtain ⟨he,hn,hf,_⟩ := hs.2 x _ ht
  refine ⟨potential_smooth α hd hi,velocity_smooth ha hd hi,
    potential_even _ _ he,?_,?_,fun h n => mode_holomorphic ha hb _ h hi n⟩
  · intro z hz
    obtain ⟨h₁,h₂⟩ := potential_exact α hd hi hn hz
    exact ⟨h₁,h₂,velocity_exact ha hd hi hn hz⟩
  · intro z hz
    have hh := hr.2.2.2.1.trans_le hz
    exact ⟨potential_zero α hd hf hh.le,velocity_zero α hd hf hh⟩

theorem Source.energy (hs : Source c l T a)
    (ha : 1 < α) (hr : Room α lo C A c l m)
    (x : X) {t : ℝ} (ht : t ∈ Icc 0 T) (i : Bool) (n : ℕ) :
    let d := radius α 20 l
    let D := iteratedFDeriv ℝ n (localized α d (a x t) i)
    (∀ z, localized α d (a x t) i z =
      ζ z.2 * PV.Convolution.component i (Kd α d (a x t) z)) ∧
    (∀ z, ‖D z‖ ≤ charge ha n * sourceMass c l) ∧
    Integrable (fun z => ‖D z‖ ^ 2) ∧
    (∫ z, ‖D z‖ ^ 2) ≤ (charge ha n * sourceMass c l)^2 := by
  have hd : 1 ≤ radius α 20 l := le_trans (by norm_num) hr.2.1
  have hi := hs.1.1 x _ ht
  obtain ⟨_,hn,_,hm⟩ := hs.2 x _ ht
  have hh := mul_le_mul_of_nonneg_left hm (charge_nonneg ha n)
  obtain ⟨h₁,h₂,h₃⟩ := physical ha hd hi i n
  exact ⟨localized_exact ha hd hi hn i,fun z => (h₁ z).trans hh,h₂,
    h₃.trans (pow_le_pow_left₀ (mul_nonneg (charge_nonneg ha n) (size_nonneg _)) hh _)⟩


variable {Y : Type*} [Nonempty Y] {τ : X → Y → Icc 0 T} {L U : X → Y → ℝ}

theorem Source.lattice (hs : Source c l T a)
    (ha : 1 < α) (hb : α < 2) (hl : 0 < lo)
    (hr : Room α lo C A c l m) (hρ : ρ ∈ Icc 0 (q l))
    (hu : ∀ x y, LateAt lo ρ A l (L x y) (U x y)) (H : ℝ) (x : X) :
    estimate α C c H l ρ m (viewed a τ x) (L x) (U x) :=
  field1 ha hb hl hr hρ (fun y => hs.1.1 x _ (τ x y).property)
    (fun y => (hs.2 x _ (τ x y).property).2.2.2) (hu x) H

theorem Source.continuity [TopologicalSpace Y] [CompactSpace Y] (hs : Source c l T a)
    (ha : 1 < α) (hb : α < 2) (hl : 0 < lo)
    (hr : Room α lo C A c l m) (hρ : ρ ∈ Icc 0 (q l))
    (ht : Continuous (Function.uncurry τ))
    (hL : Continuous (Function.uncurry L)) (hU : Continuous (Function.uncurry U))
    (hu : ∀ x y, LateAt lo ρ A l (L x y) (U x y)) (H : ℝ) :
    stable α C H l ρ m a τ L U :=
  field1_continuous ha hb hl hr hρ hs.1 (fun x t h => (hs.2 x t h).2.2) ht hL hU hu H

open Scales FrameChain

theorem thin_source {b : ℝ} {i : ℕ} (hl : 32 ≤ Scales.L b i) :
    TrialYoung.radius b i ≤ 1/32 := by
  rw [TrialYoung.radius,inv_eq_one_div]
  have hL : 1 ≤ Scales.L b i := le_trans (by norm_num) hl
  exact one_div_le_one_div_of_le (by norm_num) (hl.trans (le_self_pow₀ hL (by decide)))


/-- Apply all estimates to the actual restricted and rescaled younger
scalar, uniformly in the finite trial assignment. -/
theorem trial_source (hα : 1 < α) (hu : α < 2) (hc : 0 < c) (hC : 1 ≤ C)
    (hl : 0 < lo) (Cₘ A : ℝ) (m : ℕ) :
    ∀ᶠ b : ℝ in atTop, ∀ first : ℝ, 0 < first →
    ∀ (W : ℕ → Schauder.Window) (B : ℝ) (n i : ℕ)
      (y : Trials W α b first c C → Stage b), Family y →
    ∀ τ : ℝ, (∀ z, (y z).admissible c C τ i) →
      let a := fun z => TrialYoung.movingData hα hu.le B n i z (y z)
      let r := 16*packetRate α c
      Room α lo Cₘ A r (Scales.L b i) m ∧ Source r (Scales.L b i) (Scales.T b) a := by
  have hr : 0 < 16*packetRate α c :=
    mul_pos (by norm_num) (packetRate_bounds (zero_lt_one.trans hα) hc).1
  filter_upwards [eventually_all_L (room hα hu hl hr Cₘ A m),
    TrialYoung.moving_source hα hu.le hc hC] with b hbs hbm
  intro first hf W B n i y hy τ had
  obtain ⟨hi,hs⟩ := hbm first hf W B n i y hy τ had
  refine ⟨hbs i,hi,?_⟩
  intro x t ht
  obtain ⟨he,hf',hm⟩ := hs x ⟨t,ht⟩
  refine ⟨he,fun q hq => (hf' q hq).2.trans (thin_source (hbs i).1),?_,?_⟩
  · rw [q_scales]
    exact fun q hq => (hf' q hq).1
  · rw [sourceMass,q_scales,next_scales]
    exact hm

end GsqgSingular.PreparedYoung


/- Jianuo Xu, CC BY 4.0. -/
module

public import GsqgSingular.PreparedOldStage
public import GsqgSingular.TrialRecover

@[expose] public section

/-!
# The same exterior projection before and after closing a trial

The continuous projection is chosen from a single family of stages
before a fixed point is known. After fixing the trial only the stage
at the chosen point needs to agree. In particular no extension of the
whole chain from the fixed point to the trial space is prescribed.
-/

noncomputable section
open Set Filter Real
open scoped ContDiff
namespace GsqgSingular.EarlyEnergy
open Scales (L H w T Q T_pos)
open TrialUpdate (Trials packetRate Entry phased agrees)
open FrameChain (Stage lengths)
open Causal.Observed (cutoff matrix)
open TrialYoung (outer movingData)
open PacketBudget (boxSize mass)
open RecoveryEnergy (Plateaus Matched)

variable {α c C C₀ Cₘ C' τ lo hi b first B S t f c₀ : ℝ} {Ω : ℕ → Schauder.Window}
  {n i m : ℕ} {ha : 1 < α} {hu : α < 2}
  {Y : Trials Ω α b first c C → Stage b}
  {P : C(Trials Ω α b first c C × Icc 0 (T b), PreparedOld.Input α C₀ (L b i))}
  {z : Trials Ω α b first c C} {y : ℕ → Stage b}

def Faithful (ha : 1 < α) (hu : α < 2) (C' B : ℝ) (n i : ℕ)
    (Y : Trials Ω α b first c C → Stage b)
    (P : C(Trials Ω α b first c C × Icc 0 (T b), PreparedOld.Input α C₀ (L b i))) : Prop :=
  ∀ (z : Trials Ω α b first c C) (y : ℕ → Stage b) {c' S : ℝ}, y i = Y z →
    LayerScale.Growth b c' C' n (lengths y) → Matched n z y →
    S ≤ T b → Plateaus ha hu B S n z y →
    ∀ t : Icc 0 (T b), (t:ℝ) ∈ Icc 0 S →
    (y i).M t = matrix ha hu.le B (T_pos b) n z i t →
    ∀ w : List Bool, EqOn (Causal.Exterior.coord (P (z,t)) w)
      (Causal.Exterior.within (boxSize α (L b i)) w
        (outer ha hu B n i (cutoff α b i) z (Y z) t)) (Causal.Exterior.box (boxSize α (L b i)))

def OnTrial (ha : 1 < α) (hu : α < 2) (Cₘ C' B : ℝ) (n i m : ℕ)
    (Y : Trials Ω α b first c C → Stage b)
    (P : C(Trials Ω α b first c C × Icc 0 (T b), PreparedOld.Input α C₀ (L b i))) : Prop :=
  ∀ (z : Trials Ω α b first c C) (y : ℕ → Stage b) {c' S : ℝ}, y i = Y z →
    LayerScale.Growth b c' C' n (lengths y) → Matched n z y →
    S ≤ T b → Plateaus ha hu B S n z y →
    ∀ t : Icc 0 (T b), (t:ℝ) ∈ Icc 0 S →
    (y i).M t = matrix ha hu.le B (T_pos b) n z i t →
    ∀ lam : ℝ, 0 < lam → lam ≤ exp ((2*C+1)*L b i) →
    ∀ j ≤ m, ∀ x : Point, |x.1| ≤ boxSize α (L b i) → |x.2| ≤ 2 →
      ‖iteratedFDeriv ℝ j (PreparedOld.speed Cₘ C lam (P (z,t))) x -
        iteratedFDeriv ℝ j (outer ha hu B n i (cutoff α b i) z (Y z) t) x‖ ≤
        exp (-50000*mass Cₘ (L b i))

theorem choose_projection (ha : 1 < α) (hu : α < 2)
    (hc : 0 < c) (hC : 1 ≤ C) (ht : 0 < τ) (ht' : τ ≤ 1)
    (hlo : 0 < lo) (hhi : lo ≤ hi) (hCₘ : 0 < Cₘ) (C' price : ℝ) (m : ℕ) :
    ∃ C₀ : ℝ, 1 ≤ C₀ ∧ ∀ᶠ b : ℝ in atTop,
    ∀ first : ℝ, 0 < first → first ≤ 1 → L b 0 ^ (-price) ≤ first ^ α →
    ∀ (Ω : ℕ → Schauder.Window) (B : ℝ) (n i : ℕ),
    ∀ (Y : Trials Ω α b first c C → Stage b), FrameChain.Family Y →
    (∀ z, (Y z).admissible c C τ i) →
    let a := fun z => movingData ha hu.le B n i z (Y z)
    let l := L b i
    ∃ P : C(Trials Ω α b first c C × Icc 0 (T b), PreparedOld.Input α C₀ l),
      (i ≤ n → Faithful ha hu C' B n i Y P) ∧ (i ≤ n → OnTrial ha hu Cₘ C' B n i m Y P) ∧
      PreparedYoung.Source (16*packetRate α c) l (T b) a ∧
      ∀ f ∈ Icc lo hi, PreparedOld.Paired α C₀ f Cₘ c C τ b m i Y a P := by
  obtain ⟨C₀,hC₀,hclass⟩ := PreparedOld.trial_class ha hu
  refine ⟨C₀,hC₀,?_⟩
  filter_upwards [PreparedOld.paired ha hu hc hC ht ht' hlo hhi hCₘ hC₀ m,
    PreparedYoung.trial_source ha hu hc hC hlo Cₘ (StripTimes.exponent α) m,
    TrialWidths.eventually_realized ha hu hc C C' price,eventually_ge_atTop (40:ℝ),
    Scales.eventually_all_L (PreparedOld.field_close ha hu (zero_le_one.trans hC) hCₘ hC₀ m)]
    with b hp hs hr hb hclose first hf hf' hprice Ω B n i Y hY had a l
  obtain ⟨P,_,_,hfix⟩ := hclass hf hc (StripTimes.width_pos α l)
    (PacketBudget.radius_pos α 20 l) (PacketBudget.box_large ha l) Ω B n i Y hY
  have he : i ≤ n → Faithful ha hu C' B n i Y P := by
    intro hni z y c' S hy hg hz hS hpl t htm hM
    have hreal := hr first hf hprice Ω z B n y hg hz i hni t
      (fun j hj => TrialYoung.fixed_square hpl hf hf' hb hS htm (hj.trans hni)) hM
    dsimp only at hreal
    rw [hy, ← PreparedOld.box_eq] at hreal
    exact hfix (z,t) hreal
  refine ⟨P,he,?_,(hs first hf Ω B n i Y hY τ had).2,hp first hf Ω B n i Y hY had P⟩
  intro hni z y c' S hy hg hz hS hpl t htm hM lam hlam hmax
  exact hclose i (P (z,t)) lam hlam hmax _ (he hni z y hy hg hz hS hpl t htm hM [])

open SmoothStability

theorem OnTrial.fixed {d : FrameChain.WaveBounds}
    {s : Trials Ω α b first c C → FrameChain.Wave → Smooth → Prop}
    {r : ℕ → Trials Ω α b first c C → Stage b → FrameChain.Wave → Smooth → Prop}
    {o : ℕ → Entry (Trials Ω α b first c C) b}
    (h : OnTrial ha hu Cₘ (FrameChain.budget d c₀ C) B n i m Y P)
    (hl : FrameChain.laws d α b c C τ c₀)
    (ho : phased Ω s r d α c C τ c₀ n o)
    (hz : agrees n o z) (hy : (o i).y z = Y z)
    (hS : S ≤ T b) (hpl : Plateaus ha hu B S n z (fun j => (o j).y z))
    (hM : EqOn ((o i).y z).M (matrix ha hu.le B (T_pos b) n z i) (Icc 0 S))
    (t : Icc 0 (T b)) (ht : (t:ℝ) ∈ Icc 0 S) :
    ∀ lam : ℝ, 0 < lam → lam ≤ exp ((2*C+1)*L b i) →
    ∀ j ≤ m, ∀ x : Point, |x.1| ≤ boxSize α (L b i) → |x.2| ≤ 2 →
      ‖iteratedFDeriv ℝ j (PreparedOld.speed Cₘ C lam (P (z,t))) x -
        iteratedFDeriv ℝ j (outer ha hu B n i (cutoff α b i) z (Y z) t) x‖ ≤
        exp (-50000*mass Cₘ (L b i)) :=
  h z (fun j => (o j).y z) hy (ho.growth_at hl z) (RecoveryEnergy.matched_of_agrees hz)
    hS hpl t ht (hM ht)

end GsqgSingular.EarlyEnergy

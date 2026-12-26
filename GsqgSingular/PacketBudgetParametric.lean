/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.PacketBudgetStart
public import GsqgSingular.PacketBudgetSurfaceClock

@[expose] public section

/-!
# Simultaneous choice of continuously varying work paths

The parameter only has a topology. The start time need not be
supplied as a continuous function. It is recovered from the common
positive drop rate of the extended shear paths.
-/

noncomputable section
namespace GsqgSingular.PacketBudget
open Horizontal Horizontal.Capped Horizontal.VerticalJet Filter Set StripTimes
open LateIteration (Tracked clamp)
open LateGraph (Moving)
open Propagator (extendLeft extendLeft_continuousOn)
open scoped Topology
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1050000

variable {F : Type*} [TopologicalSpace F] {P : F → Moving}
    {G : Grid} {m : ℕ} {l ε K R E L c a : ℝ}
    {err : ℝ → ℝ → ℝ → ℝ → ℂ} {lam B : F → ℝ → ℝ}

theorem clamped_scale
    (h : ∀ x, TimeChange.Evolution (P x).a (q l) (P x).S (P x).f E (lam x) (B x))
    (hs : ∀ x, TendstoUniformlyOn (fun y => extendLeft (P y).a (lam y))
      (extendLeft (P x).a (lam x)) (𝓝 x) (Icc a 0)) :
    Continuous fun z : F × Icc a (0:ℝ) => lam z.1 (clamp (Icc a 0) (P z.1) z.2) := by
  let U := fun x => (⟨fun t => extendLeft (P x).a (lam x) t,
    continuousOn_iff_continuous_domRestrict.mp
      (extendLeft_continuousOn (a := a) (Hyperplane.clockSchedule (h x) (q_pos l)).cont_lam)⟩ :
    C(Icc a (0:ℝ),ℝ))
  have hc : Continuous U := by
    refine continuous_iff_continuousAt.mpr fun z => ContinuousMap.tendsto_iff_tendstoUniformly.mpr ?_
    exact tendstoUniformlyOn_iff_tendstoUniformly_comp_coe.mp (hs z)
  have he : Continuous fun z : F × Icc a (0:ℝ) => U z.1 z.2 :=
    (hc.comp continuous_fst).eval continuous_snd
  refine he.congr fun z => ?_
  change lam z.1 (max (P z.1).a z.2.val) = lam z.1 (projIcc (P z.1).a 0 (P z.1).interval z.2.val)
  rw [coe_projIcc,min_eq_right z.2.property.2]

def TrackedWork (P : F → Moving) (a : ℝ) (G : Grid) (K ε : ℝ) (m : ℕ)
    (lam : F → ℝ → ℝ) (err : ℝ → ℝ → ℝ → ℝ → ℂ) (L : ℝ) : Prop :=
  ∃ U : ∀ x, (P x).Paths G K (domain ε) m, Tracked (Icc a 0) U ∧
    ∀ x, ‖U x‖ ≤ 2*L ∧ (P x).workMass (U x) ≤ 4*L ∧
      ∀ (t : (P x).Time) X (y : domain ε), workValue (U x) X t y =
        err (lam x t) ((P x).r t) X y

theorem select_tracked (h₀ : 0 < ε) (hε : ε ≤ 1/10)
    (hL : 1 ≤ nextScale l) (hR : 0 < R) (hK : 0 ≤ K)
    (h : ∀ x, TimeChange.Evolution (P x).a (q l) (P x).S (P x).f E (lam x) (B x))
    (hf : ∀ x, (P x).f ≤ R) (hr : ∀ x, (P x).r₀ = start l)
    (hh : ∀ x, (P x).h ≤ R) (hg : ∀ x, c * nextScale l ≤ (P x).h * (P x).S)
    (ha : ∀ x, a ≤ (P x).a) (hhc : Continuous fun x => (P x).h)
    (hs : ∀ x, TendstoUniformlyOn (fun y => extendLeft (P y).a (lam y))
      (extendLeft (P x).a (lam x)) (𝓝 x) (Icc a 0))
    (hb : ∀ x, TendstoUniformlyOn (fun y => extendLeft (P y).a (B y))
      (extendLeft (P x).a (B x)) (𝓝 x) (Icc a 0))
    (he : ∀ (T : Type) [Nonempty T] (u v : T → ℝ), (∀ t, 0 ≤ u t) → (∀ t, 0 < v t) →
      ((∀ t, v t ≤ edge c l ∧ u t ≤ q l ^ (⌈E⌉₊:ℝ)) ∨
        (∀ t, v t ≤ start l ∧ u t ≤ R+1)) →
      UniformError G m m K (R/16) ε u v err L) :
    TrackedWork P a G K ε m lam err L := by
  have hstart : Continuous fun x => (P x).a :=
    continuous_start (fun x => Hyperplane.clockSchedule (h x) (q_pos l))
      (inv_pos.mpr (pow_pos (q_pos l) 3)) (fun x => ⟨ha x,(P x).interval⟩) hb
  have each (x) : ∃ U : (P x).Paths G K (domain ε) m,
      ‖U‖ ≤ 2*L ∧ (P x).workMass U ≤ 4*L ∧
      ∀ (t : (P x).Time) X (y : domain ε), workValue U X t y =
        err (lam x t) ((P x).r t) X y := by
    let : Nonempty (P x).Time := Moving.time_nonempty _
    exact moving_work (P x) (h x) (hf x) (hr x).le (hg x) h₀ hε hK (he (P x).Time)
  choose U hU hw hu using each
  exact ⟨U,tracked_clock h₀ hε hL hR hK (div_nonneg hR.le (by norm_num)) lam B
    h hf hr hh hg hstart hhc (clamped_scale h hs) he U hu,fun x => ⟨hU x,hw x,hu x⟩⟩

end GsqgSingular.PacketBudget

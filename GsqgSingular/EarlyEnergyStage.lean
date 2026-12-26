/- Jianuo Xu, CC BY 4.0. -/
module

public import GsqgSingular.EarlyEnergyFamily
public import GsqgSingular.PreparedYoungStage

@[expose] public section

/-!
# The early data from an admissible trial stage

The admissible stage supplies the matrix, growth estimates and clock.
The joining time is the crossing already used on the late interval.
A continuous exterior observation given on the compact physical time
interval is evaluated there without modifying any of its values.
-/

noncomputable section
open Set Filter Real
open scoped ContDiff Topology
namespace GsqgSingular.EarlyEnergy

open Scales (L H T T_pos Q)
open PacketBudget (q_scales)
open StripTimes (q)
open FrameChain (Stage)

variable {X : Type*} [TopologicalSpace X] {α b c C C₀ τ lo hi f l S : ℝ}
  {i : ℕ} {p : Tuning} {y : Stage b}

def project (P : C(X × Icc 0 (T b), PreparedOld.Input α C₀ l)) (x : X)
    (t : ℝ) : PreparedOld.Input α C₀ l :=
  P (x,projIcc 0 (T b) (T_pos b).le t)

theorem project_at (P : C(X × Icc 0 (T b), PreparedOld.Input α C₀ l)) (x : X)
    (t : Icc 0 (T b)) : project P x t = P (x,t) := by
  simp [project]

theorem project_cont (P : C(X × Icc 0 (T b), PreparedOld.Input α C₀ l)) :
    Continuous (fun z : X × Icc 0 (T b) => project P z.1 z.2) := by
  simp only [project_at]
  exact P.continuous

def FrameData.atStage (p : Tuning) (had : y.admissible c C τ i)
    (hb : 8 ≤ b) (ht : 0 ≤ τ) (ht' : τ ≤ 1) (hf : f ∈ Icc lo hi)
    (hS : S ∈ Icc 0 (Scales.T b))
    (hj : TimeChange.freq f (Scales.T b) y.F.g S =
      q (L b i) ^ StripTimes.exponent p.α) :
    FrameData p C lo hi (L b i) := by
  exact ⟨Scales.T b,Scales.H b i,c,τ,S,f,y.M,y.F,y.ref,
    PreparedYoung.stage_data hb ht ht' had,hf,hS,hj,had.cont,
    fun t h => EarlyStretch.box_of_norm (had.size t h)⟩

namespace Family

variable {Y : X → Stage b} {s : X → ℝ}

def stages (p : Tuning) (hy : FrameChain.Family Y)
    (had : ∀ x, (Y x).admissible c C τ i)
    (hb : 8 ≤ b) (ht : 0 ≤ τ) (ht' : τ ≤ 1) (hf : f ∈ Icc lo hi)
    (hs : Continuous s) (hT : ∀ x, s x ∈ Icc 0 (T b))
    (hj : ∀ x, TimeChange.freq f (T b) (Y x).F.g (s x) =
      q (L b i) ^ StripTimes.exponent p.α) :
    Family p C lo hi (L b i) (T b) (H b i) X where
  c := fun _ => c
  τ := fun _ => τ
  S := s
  f := f
  N := fun x => (Y x).M
  F := fun x => (Y x).F
  b := fun x => (Y x).ref
  time := (T_pos b).le
  continuous := hy.matrix
  duration := hs
  endTime := hT
  frequency := hf
  data := fun x => PreparedYoung.stage_data hb ht ht' (had x)
  join := hj
  bound := fun x t ht => EarlyStretch.box_of_norm ((had x).size t ht)

omit [TopologicalSpace X] in
theorem interval (hb : 8 ≤ b) (ht : 0 ≤ τ) (ht' : τ ≤ 1)
    (had : ∀ x, (Y x).admissible c C τ i)
    (hs : ∀ x, s x ∈ Ioo (T b-τ*L b i^40/H b i) (T b)) :
    ∀ x, s x ∈ Ioo 0 (T b) := fun x =>
  ⟨(sub_nonneg.mpr (PreparedYoung.stage_data hb ht ht' (had x)).window).trans_lt (hs x).1,
    (hs x).2⟩

def fromClock (p : Tuning) (hy : FrameChain.Family Y)
    (had : ∀ x, (Y x).admissible c C τ i)
    (hb : 8 ≤ b) (ht : 0 ≤ τ) (ht' : τ ≤ 1) (hf : f ∈ Icc lo hi)
    (hs : ∀ x, s x ∈ Ioo (T b-τ*L b i^40/H b i) (T b))
    (hj : ∀ x, TimeChange.freq f (T b) (Y x).F.g (s x) =
      q (L b i) ^ StripTimes.exponent p.α)
    (hk : ClockContinuity.Coefficients p.α (q (L b i)*H b i) f (q (L b i))
      (fun x => (Y x).F) (fun x => (Y x).ref) s) :
    Family p C lo hi (L b i) (T b) (H b i) X :=
  stages p hy had hb ht ht' hf hk.change.start
    (fun x => Ioo_subset_Icc_self (interval hb ht ht' had hs x)) hj

end Family

end GsqgSingular.EarlyEnergy

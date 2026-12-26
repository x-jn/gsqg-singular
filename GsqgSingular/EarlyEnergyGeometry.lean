/- Jianuo Xu, CC BY 4.0. -/
module

public import GsqgSingular.EarlyEnergyFrame

@[expose] public section

/-!
# The early packet estimate

The conditional velocity bound used during the bootstrap and the final
sharp support estimate are consequences of the same characteristic
argument. The result holds for every regular solution with the prescribed
trace. In particular it applies to the continuously selected solution.
-/

noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology ContDiff NNReal
namespace GsqgSingular.EarlyEnergy
open StripTimes (q q_pos nextScale)
open PacketBudget (radius)
open GlobalEnergy (step)
open EarlyProfile (Margins frequencyExponent)

def tube (p : Tuning) (l : ℝ) : Set Point :=
  {x : Point | |x.1| ≤ radius p.α 60 l/2 ∧ 85/100 ≤ |x.2| ∧ |x.2| ≤ 115/100}

structure Stream.Geometry (s : Stream) (p : Tuning) (l S : ℝ) (W : Path) : Prop where
  slab : ∀ t ∈ Icc 0 S, (∀ r ∈ Icc t S, ∀ j y, |step 1 j ((W-s.Wb) r) y| ≤ 1) →
    Margins (W t) ∧
    (∀ x ∈ tsupport ((W-s.Wb) t), |(s.vel p l W t x).1 - 2*s.χ t*x.1| ≤ q l ^ 4) ∧
    tsupport ((W-s.Wb) t) ⊆ tube p l

structure Stream.Result (s : Stream) (p : Tuning) (l S : ℝ) (W : Path)
    (V Y : Velocity) (i : ℕ) : Prop where
  control : s.Control p l W S
  accurate : s.Accurate p l W S V Y i
  margins : ∀ t ∈ Icc 0 S, Margins (W t)
  support : ∀ t ∈ Icc 0 S, tsupport ((W-s.Wb) t) ⊆ tube p l

namespace FrameData
variable {p : Tuning} {H lo hi l : ℝ} {W Wb : Path} {O Y V U : Velocity} {g : Field} {i : ℕ}

theorem geometry (p : Tuning) (H hi : ℝ) (hlo : 0 < lo) :
    ∀ᶠ l : ℝ in atTop, ∀ d : FrameData p H lo hi l, ∀ Wb O Y g W,
      (d.stream Wb O Y).Physical p l d.S g →
      (d.stream Wb O Y).Solution p l d.S g W →
      (d.stream Wb O Y).Geometry p l d.S W := by
  filter_upwards [EarlyProfile.moving_support p.lower p.upper p.decay p.slow
    zero_le_one p.B p.V H p.C hi] with l h d Wb O Y g W a b
  obtain ⟨K,hK⟩ := b.drift
  refine ⟨h d.T d.P d.c d.τ d.S d.f d.F d.b O Y Wb W p.m K
    d.data d.bound (hlo.trans_le d.frequency.1) d.frequency.2 d.time d.join
    a.slowRange a.slow.lower b.range b.profile hK b.transport b.difference
    ?_ ?_ a.youngX (fun _ ht => a.margins ht)
    (fun _ ht => (a.slow_cb ht).one (by omega)) ?_ ?_ ?_⟩
  · intro t ht x
    rw [one_mul]
    exact norm_coord (a.oldBound t ht) x
  · intro t ht x
    rw [one_mul]
    exact norm_coord (a.youngBound t ht) x
  · rw [b.terminal]
    exact a.joinOne
  · rw [b.terminal]
    exact a.joinZero
  · rw [b.terminal]
    exact a.joinX

theorem withTrace (d : FrameData p H lo hi l) (h : ScaleReady p H hi l)
    (hlo : 0 < lo) (hL : cutBound p.m ≤ p.L)
    (a : (d.stream Wb O Y).Physical p l d.S g)
    (b : (d.stream Wb O Y).Solution p l d.S g W)
    (j : (d.stream Wb O Y).Geometry p l d.S W) :
    (d.stream Wb O Y).WithTrace p l W d.S := by
  refine ⟨?_,fun t ht => a.data h.ready ht (d.positive Wb O Y t ht) h.support h.edge hL,
    d.shear h hlo Wb O Y,fun t ht hu => (j.slab _ ht hu).2.1⟩
  rw [Pi.sub_apply,b.terminal]
  exact a.trace d.time.1

end FrameData

end GsqgSingular.EarlyEnergy

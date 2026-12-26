/- Jianuo Xu, CC BY 4.0. -/
module

public import GsqgSingular.EarlyEnergyResult
public import GsqgSingular.EarlyEnergyUniform

@[expose] public section

/-!
# Returning the packet to time zero

At order i take m = max 6 (i+3). The clock growth allowance and the
uniform derivative bound of the actual horizontal cutoff are chosen
here. The terminal trace, the slow profile, and the two prepared fields
are the inputs. Both the known drift and the true residual use the
principal-value operator. Only the velocity of the unknown perturbation
in the evolution uses the regularized kernel.

* `estimate` controls any regular solution with this trace.
* `early` includes existence from the characteristic construction.
* `Stream.Accurate.combined` gives the bound on the sum of the Cᵢ and
  Sobolev norms on the physical box.
-/

noncomputable section
open Set Filter Real
namespace GsqgSingular.EarlyEnergy
open StripTimes (q nextScale epsilon)
open PacketBudget (boxSize)
open EarlyProfile (frequencyExponent)

structure Parameters where
  α : ℝ
  c : ℝ
  C : ℝ
  B : ℝ
  V : ℝ
  D : ℝ
  H : ℝ
  lo : ℝ
  hi : ℝ
  lower : 1 < α
  upper : α < 2
  decay : 0 < c
  mass : 1 ≤ C
  slow : 1 ≤ D
  strain : 1 ≤ H
  positive : 0 < lo
  window : lo ≤ hi

def order (i : ℕ) := max 6 (i+3)

def Parameters.tune (a : Parameters) (i : ℕ) : Tuning where
  α := a.α
  c := a.c
  C := a.C
  B := a.B
  V := a.V
  G := (((order i):ℝ)+1)*(frequencyExponent a.H a.hi a.lo+1)
  D := a.D
  L := cutBound (order i)
  m := order i
  lower := a.lower
  upper := a.upper
  decay := a.decay
  mass := a.mass
  growth := by
    have h₁ := a.positive
    have h₂ := h₁.trans_le a.window
    have h₃ := zero_lt_one.trans_le a.strain
    unfold frequencyExponent
    positivity
  slow := a.slow
  cut := cutBound_nonneg _
  order := le_max_left _ _

theorem Parameters.reserve (a : Parameters) (i : ℕ) : i+3 ≤ (a.tune i).m :=
  le_max_right _ _

theorem on_prefix (a : Parameters) (i : ℕ) :
    ∀ᶠ l : ℝ in atTop, ∀ d : FrameData (a.tune i) a.H a.lo a.hi l,
      ∀ Wb O Y g W,
      (d.stream Wb O Y).Physical (a.tune i) l d.S g →
      (d.stream Wb O Y).Solution (a.tune i) l d.S g W →
      (d.stream Wb O Y).EarlyBounds (a.tune i) l d.S W i :=
  FrameData.on_prefix a.positive a.window a.strain rfl le_rfl (a.reserve i)

theorem estimate (a : Parameters) (i : ℕ) :
    ∀ᶠ l : ℝ in atTop, ∀ d : FrameData (a.tune i) a.H a.lo a.hi l,
      ∀ Wb O Y g W V U,
      (d.stream Wb O Y).Physical (a.tune i) l d.S g →
      (d.stream Wb O Y).Solution (a.tune i) l d.S g W →
      (d.stream Wb O Y).Exterior (a.tune i) l d.S V U i →
      (d.stream Wb O Y).Result (a.tune i) l d.S W V U i :=
  FrameData.estimate a.positive a.window a.strain rfl le_rfl (a.reserve i)

theorem early (a : Parameters) (i : ℕ) :
    ∀ᶠ l : ℝ in atTop, ∀ d : FrameData (a.tune i) a.H a.lo a.hi l,
      ∀ Wb O Y g V U,
      (d.stream Wb O Y).Physical (a.tune i) l d.S g →
      (d.stream Wb O Y).Exterior (a.tune i) l d.S V U i →
      ∃ W : Path, (d.stream Wb O Y).Solution (a.tune i) l d.S g W ∧
        (d.stream Wb O Y).Result (a.tune i) l d.S W V U i ∧
        ∀ t ∈ Icc 0 d.S,
          sobolev i ((W-Wb) t) ≤ exp (-(a.c/2)*nextScale l) ∧
          Cb i ((W-Wb) t) (epsilon l ^ 2) ∧
          let r := (d.stream Wb O Y).residual (a.tune i) l W V U t
          localCb i (boxSize a.α l) r + localSobolev i (boxSize a.α l) r ≤
            exp (-250 * q l ^ a.C) := by
  have hi := a.reserve i
  filter_upwards [FrameData.solve a.positive a.window a.strain rfl le_rfl hi,
    Stream.cb_epsilon (a.tune i)] with l h he d Wb O Y g V U hb hx
  obtain ⟨W,hw,hr⟩ := h d Wb O Y g V U hb hx
  refine ⟨W,hw,hr,fun t ht => ⟨hr.control.small _ ht i (by omega),
    he _ W d.S hr.control hw.toRegular _ ht i (by omega),hr.accurate.combined ht⟩⟩

end GsqgSingular.EarlyEnergy

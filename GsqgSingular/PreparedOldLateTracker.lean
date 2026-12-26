/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.PreparedOldLateComposition
public import GsqgSingular.PreparedOldLateVariation
public import GsqgSingular.YoungStripLateConsistency

@[expose] public section

/-!
# Composition commutes with constant extension of the clock

The two time intervals, allowances and frequency caps are distinct.
The common representative is identified by Fourier inversion and
unique differentiability on the two closed vertical bands.
-/

noncomputable section
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 800000

open Real Set Filter
open scoped ENNReal Topology ContDiff
namespace GsqgSingular.PreparedOld.Late
open Horizontal Horizontal.VerticalJet
open StripTimes (q q_pos epsilon nextScale)
open PacketBudget (boxSize cap)
open PeriodicYoung (target)
open YoungStrip.Late (Family price)

variable {α C₀ C H ε l lo A : ℝ} {m : ℕ}
open LateIteration (uniform clamp pad Common)
open LateGraph (Moving)
open Horizontal.Capped (Grid Space weight synth)
open YoungStrip (eval atom)
open YoungStrip.Late (plain)

variable {P : Moving} {I : Set ℝ} [CompactSpace I]

theorem pad_weight (I : Set ℝ) [CompactSpace I] (K k : ℝ)
    (u : C(P.Time,Jet (domain ε) m)) :
    weight (uniform I) 0 k (u.comp (clamp I P)) ≤
      weight (YoungStrip.Late.uniform P.W) (ENNReal.ofReal K) k u := by
  refine Weights.envelope_le _ _ _ (Capped.weight_nonneg ..) fun t => ?_
  let s := clamp I P t
  rw [Capped.factor_eq]
  change exp (0 * Capped.height 0 k) / 1 * Horizontal.A 1 k (u s) ≤ _
  rw [zero_mul,exp_zero,div_one,one_mul]
  have hw := (Capped.atFreq (YoungStrip.Late.uniform P.W) (ENNReal.ofReal K) k).le_envelope
    k u s
  rw [Capped.factor_eq,show (YoungStrip.Late.uniform P.W).w s = 1 from rfl,div_one] at hw
  refine le_trans ?_ hw
  exact le_mul_of_one_le_left (A_nonneg zero_le_one k _) (Real.one_le_exp
    (mul_nonneg (P.W.ρ_nonneg s) (Capped.height_nonneg ..)))

theorem pad_norm (I : Set ℝ) [CompactSpace I] (u : Graph P ε C H l m) :
    ‖pad I u‖ ≤ ‖plain P.W ε C H l m u‖ := by
  refine hasSum_le ?_ (Capped.hasSum_weight (pad I u))
    (Capped.hasSum_weight (plain P.W ε C H l m u))
  intro j
  unfold plain
  rw [LateIteration.pad_coeff,YoungStrip.Late.normalize_coeff]
  exact pad_weight I _ _ _

theorem pad_eval (I : Set ℝ) [CompactSpace I] (u : Graph P ε C H l m)
    (x : ℝ) (t : I) (y : domain ε) :
    eval (PreparedYoung.packetGrid H l) 0 (uniform I) m x t y (pad I u) =
      Form.atPoint P ε C H l m x (clamp I P t) y u := by
  refine YoungStrip.Late.eval_eq_of_atoms (fun j => ?_) x
  simp only [atom,LateIteration.pad_coeff,ContinuousMap.comp_apply]

variable {R : P.Time → Input α C₀ l} {L U : P.Time → ℝ} {B D : ℤ → ℝ}

abbrev extended (I : Set ℝ) [CompactSpace I] (P : Moving) (C H : ℝ)
    (R : P.Time → Input α C₀ l) (L U : P.Time → ℝ) :=
  signal C H (R ∘ clamp I P) (L ∘ clamp I P) (U ∘ clamp I P)

theorem Form.pad_send (h : Form P ε C H l m R L U B)
    (hi : YoungStrip.Late.Input (PreparedYoung.packetGrid H l) 0 (uniform I) ε m (extended I P C H R L U) D)
    {u : Graph P ε C H l m} (hu : ‖plain P.W ε C H l m u‖ ≤ 1/32) :
    pad I (h.send u) = hi.compose (pad I u) := by
  have hh := (pad_norm I u).trans hu
  refine Capped.ext fun j => ContinuousMap.ext fun t => ?_
  refine YoungStrip.Late.coeff_eq_of_atoms hi.lower hi.upper (fun y =>
    YoungStrip.Late.atoms_eq_of_cell fun x _ => ?_) j
  rw [pad_eval,h.synth hu,hi.eval_compose hh,pad_eval]
  rfl

variable {X : Type*} [TopologicalSpace X] {Q : X → Moving}
    {F : ∀ a, (Q a).Time → Input α C₀ l} {a b : ∀ x, (Q x).Time → ℝ}
    {W : X → ℤ → ℝ}

def pull {Y : Type*} (I : Set ℝ) [CompactSpace I] (Q : X → Moving)
    (F : ∀ x, (Q x).Time → Y) (x : X) (t : I) := F x (clamp I (Q x) t)

theorem Platform.tracked [Nonempty I] (p : Platform α C C₀ H lo l)
    (h : ∀ x, Form (Q x) ε C H l m (F x) (a x) (b x) (W x))
    (hF : Continuous (Function.uncurry (pull I Q F)))
    (hL : Continuous (Function.uncurry (pull I Q a)))
    (hU : Continuous (Function.uncurry (pull I Q b)))
    (h₁ : ∀ x t, lo ≤ a x t)
    (h₂ : ∀ x t, a x t ≤ exp ((2*H+1)*l))
    (h₃ : ∀ x t, b x t ∈ Icc 0 (q l ^ A)) :
    ContinuousFamily I Q ε C H l m (fun x => (h x).send) := by
  let V := fun x => extended I (Q x) C H (F x) (a x) (b x)
  let d := fun x => reserve C H lo A m (pull I Q F x) (pull I Q a x)
  have h₁' : ∀ x t, lo ≤ pull I Q a x t := fun x t => h₁ _ _
  have h₂' : ∀ x t, pull I Q a x t ≤ exp ((2*H+1)*l) := fun x t => h₂ _ _
  have h₃' : ∀ x t, pull I Q b x t ∈ Icc 0 (q l ^ A) := fun x t => h₃ _ _
  have hi (x : X) : YoungStrip.Late.Input (PreparedYoung.packetGrid H l) 0 (uniform I) ε m (V x) (d x) :=
    p.input (h₁' x) (h₂' x) m (h x).lower (h x).upper
      (hF.comp (.prodMk_right x)) (hL.comp (.prodMk_right x)) (hU.comp (.prodMk_right x))
      (h₃' x) (uniform I) (fun _ => rfl) (fun _ => le_rfl)
      (fun t => p.2.2.1.le.trans (h₁' x t)) 0
  have hvar : Varies V := p.varies hF hL hU
  have hfin : finiteModes V := p.finite h₁' (pull I Q F) (pull I Q b)
  intro u hu hs
  have hcont := hvar.compose_continuous hfin hi (u := fun x => pad I (u x))
    hu (fun x => (pad_norm I _).trans (hs x))
  exact hcont.congr fun x => ((h x).pad_send (hi x) (hs x)).symm

end GsqgSingular.PreparedOld.Late

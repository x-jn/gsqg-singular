/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.PreparedOldLateDefs
public import GsqgSingular.PreparedOldLateInput
public import GsqgSingular.PreparedOldLocalized
public import GsqgSingular.YoungStripLateReal

@[expose] public section

/-!
# Full-lattice old stream and graph substitution

The Taylor operator is applied before any cap projection. Uniform
bounds on the centered coefficients suffice even for the true mean.
Its physical evaluation is proved by synthesis for every X.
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
open LateGraph (Moving)
open LateIteration (Parity)
open YoungStrip (eval atom flip atom_value atom_even atom_conj eval_odd)
open YoungStrip.Late (uniform plain priced)
open scoped ComplexConjugate

theorem cell (R : Input α C₀ l) (H : ℝ) (hΞ : 0 < cutoff α C C₀ l)
    {a : ℝ} (ha : 0 < a) (x y : ℝ) :
    HasSum (fun j => Capped.phase (grid H l) j x * coeff C H a R j y)
      (stream C H a R (x/a,y) : ℂ) := by
  have h := sharp_hasSum hΞ (mesh_pos (grid H l) ha) (degree C l) (data R) (x/a) y
  simp_rw [graph_phase (grid H l) ha] at h
  rw [show (stream C H a R (x/a,y):ℂ) =
      sharp (degree C l) (cutoff α C C₀ l) (mesh (grid H l) a) (data R) (x/a) y from
      plane_repr _ _ _ _ _ _]
  exact h.congr_fun fun j => mul_comm _ _

theorem centered {T : Type*} (R : T → Input α C₀ l) (L U : T → ℝ) (t : T)
    (H : ℝ) (hΞ : 0 < cutoff α C C₀ l) (ha : 0 < L t) (x y : ℝ) :
    HasSum (fun j => Capped.phase (grid H l) j x * signal C H R L U t j y)
      ((U t * (stream C H (L t) (R t) (x/L t,y) -
        stream C H (L t) (R t) (x/L t,0)):ℝ):ℂ) := by
  rw [Complex.ofReal_mul,Complex.ofReal_sub]
  refine (((cell (R t) H hΞ ha x y).sub (cell (R t) H hΞ ha x 0)).mul_left
    (U t:ℂ)).congr_fun fun j => ?_
  simp only [Complex.ofReal_zero,signal]
  ring

variable {P : Moving} {R : P.Time → Input α C₀ l} {L U : P.Time → ℝ} {B : ℤ → ℝ}

abbrev Form (P : Moving) (ε C H l : ℝ) (m : ℕ) (R : P.Time → Input α C₀ l)
    (L U : P.Time → ℝ) (B : ℤ → ℝ) :=
  YoungStrip.Late.Input (PreparedYoung.packetGrid H l) (ENNReal.ofReal (cap C l)) (uniform P.W) ε m
    (signal C H R L U) B

namespace Form
variable (h : Form P ε C H l m R L U B)
    {u v : Graph P ε C H l m}
    (hu : ‖plain P.W ε C H l m u‖ ≤ 1/32)
    (hv : ‖plain P.W ε C H l m v‖ ≤ 1/32)

def send (h : Form P ε C H l m R L U B) (u : Graph P ε C H l m) :
    Graph P ε C H l m :=
  priced P.W ε C H l m (h.compose (plain P.W ε C H l m u))

include hu
theorem analytic : AnalyticAt ℂ h.send u :=
  ((priced P.W ε C H l m).analyticAt _).comp
    ((h.analyticAt hu).comp ((plain P.W ε C H l m).analyticAt u))

include hv in
theorem norm_le :
    ‖h.send u - h.send v‖ ≤ YoungStrip.Late.constant m * (∑' j, B j) * ‖u-v‖ := by
  have h₁ := YoungStrip.Late.Input.weighted h (Capped.reciprocal P.W.w P.W.w_pos) hu hv
  unfold send priced
  rw [← map_sub,YoungStrip.Late.restore_norm]
  refine h₁.trans_eq ?_
  rw [← map_sub,← YoungStrip.Late.restore_norm,YoungStrip.Late.restore_normalize]

include hv in
theorem weighted (σ : C(P.Time,ℂ)) :
    let M := YoungStrip.Late.timeWeight P.W ε C H l m σ
    ‖M (h.send u - h.send v)‖ ≤ YoungStrip.Late.constant m * (∑' j, B j) * ‖M (u-v)‖ := by
  intro M
  have h₁ := YoungStrip.Late.Input.weighted h (Capped.reciprocal P.W.w P.W.w_pos * σ) hu hv
  unfold send priced
  dsimp only [M,YoungStrip.Late.timeWeight]
  rw [← map_sub,YoungStrip.Late.restore_clock_norm]
  refine h₁.trans_eq ?_
  rw [← map_sub,← YoungStrip.Late.restore_clock_norm,YoungStrip.Late.restore_normalize]

abbrev atPoint (P : Moving) (ε C H l : ℝ) (m : ℕ) (x : ℝ) (t : P.Time) (y : domain ε) :=
  eval (PreparedYoung.packetGrid H l) (ENNReal.ofReal (cap C l)) P.W m x t y

theorem synth (x : ℝ) (t : P.Time) (y : domain ε) :
    atPoint P ε C H l m x t y (h.send u) =
      ∑' j, Capped.phase (PreparedYoung.packetGrid H l) j x *
        signal C H R L U t j ((y.val:ℂ) + atPoint P ε C H l m x t y u) := by
  unfold atPoint send priced
  rw [YoungStrip.Late.restore_eval]
  refine (h.eval_compose hu t x y).trans ?_
  unfold plain
  rw [YoungStrip.Late.normalize_eval]

theorem physical (hΞ : 0 < cutoff α C C₀ l) (t : P.Time) (ht : 0 < L t)
    (x : ℝ) (y : domain ε) (hr : Capped.Hermitian u) :
    atPoint P ε C H l m x t y (h.send u) =
      ((U t * (stream C H (L t) (R t) (x/L t,y.val + Capped.field u t (x,y)) -
        stream C H (L t) (R t) (x/L t,0)):ℝ):ℂ) := by
  rw [h.synth hu x t y]
  unfold atPoint
  rw [YoungStrip.Late.eval_field hr,← Complex.ofReal_add]
  exact (centered R L U t H hΞ ht x _).tsum_eq

include hv in
theorem physical_sub (hΞ : 0 < cutoff α C C₀ l) (t : P.Time) (ht : 0 < L t)
    (x : ℝ) (y : domain ε) (hr : Capped.Hermitian u) (hs : Capped.Hermitian v) :
    atPoint P ε C H l m x t y (h.send u - h.send v) =
      ((U t * (stream C H (L t) (R t) (x/L t,y.val + Capped.field u t (x,y)) -
        stream C H (L t) (R t) (x/L t,y.val + Capped.field v t (x,y))):ℝ):ℂ) := by
  rw [map_sub,h.physical hu hΞ t ht x y hr,h.physical hv hΞ t ht x y hs,
    ← Complex.ofReal_sub,← mul_sub,sub_sub_sub_cancel_right]

theorem real (hΞ : 0 < cutoff α C C₀ l) (hL : ∀ t, 0 < L t)
    (hr : Capped.Hermitian u) : Capped.Hermitian (h.send u) := by
  refine (YoungStrip.Late.hermitian_iff _).mpr fun t y j =>
    atom_conj _ t y (fun x => ?_) j
  have he := h.physical hu hΞ t (hL t) x y hr
  change conj (atPoint P ε C H l m x t y (h.send u)) =
    atPoint P ε C H l m x t y (h.send u)
  rw [he,Complex.conj_ofReal]

theorem symmetry (t : P.Time) (y : domain ε)
    (ho : ∀ j, atom u t (flip y) (-j) = -atom u t y j) (j : ℤ) :
    atom (h.send u) t (flip y) (-j) = atom (h.send u) t y j := by
  refine atom_even _ t y (fun x => ?_) j
  change atPoint P ε C H l m (-x) t (flip y) (h.send u) =
    atPoint P ε C H l m x t y (h.send u)
  rw [h.synth hu,h.synth hu,← (Equiv.neg ℤ).tsum_eq]
  refine tsum_congr fun i => ?_
  have ho' : atPoint P ε C H l m (-x) t (flip y) u =
      -atPoint P ε C H l m x t y u := eval_odd u t y ho x
  have hs (z : ℂ) :
      coeff C H (L t) (R t) (-i) (-z) = coeff C H (L t) (R t) i z := by
    simpa only [iteratedDeriv_zero,pow_zero,one_mul] using
      coeff_even C H (L t) (R t) i 0 z
  have h₀ := hs 0
  rw [neg_zero] at h₀
  rw [Equiv.neg_apply,YoungStrip.phase_flip,ho',show (flip y).val = -y.val from rfl,
    Complex.ofReal_neg,← neg_add,signal,signal,hs,h₀]

theorem parity (hΞ : 0 < cutoff α C C₀ l) (hL : ∀ t, 0 < L t)
    (hr : Parity (-1) u) : Parity 1 (h.send u) := by
  refine ⟨h.real hu hΞ hL hr.1,?_⟩
  intro j t y
  have ho (i : ℤ) : atom u t (flip y) (-i) = -atom u t y i := by
    rw [atom_value,atom_value]
    rw [show (flip y).val = -y.val from rfl]
    simpa only [neg_one_mul] using hr.2 i t y
  have hs := h.symmetry hu t y ho j
  rw [atom_value,atom_value] at hs
  rw [one_mul]
  exact hs

end Form
end GsqgSingular.PreparedOld.Late

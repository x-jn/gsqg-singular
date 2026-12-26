/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.SlowGraphReality
public import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section

/-!
# A real even potential gives a real odd Picard step

Symmetry is proved in physical space before taking the Banach limit.
The argument does not presume either a Fourier inversion formula or
symmetry of an arbitrary complex graph.
-/

noncomputable section
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 850000
open Set
open scoped ENNReal
namespace GsqgSingular.SlowGraph.Clock
open Causal Horizontal Horizontal.Capped Horizontal.VerticalJet

variable {T ε : ℝ} {C : Clock T} {G : Grid} {m : ℕ}

theorem constant_time {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (C : Clock T) {f : Time T → Y}
    (h : ∀ t : Time T, HasDerivWithinAt (fun s => f (C.clip s)) 0 (Icc 0 T) t.val)
    (t : Time T) : f t = f C.start := by
  have hd : DifferentiableOn ℝ (fun s => f (C.clip s)) (Icc 0 T) :=
    fun x hx => (h ⟨x,hx⟩).differentiableWithinAt
  have h₀ : ∀ x ∈ Ico (0:ℝ) T, derivWithin (fun s => f (C.clip s)) (Icc 0 T) x = 0 :=
    fun x hx => (h ⟨x,Ico_subset_Icc_self hx⟩).derivWithin
      (uniqueDiffOn_Icc C.time x (Ico_subset_Icc_self hx))
  have he := constant_of_derivWithin_zero hd h₀ t.val t.property
  rw [C.clip_val, C.clip_eq (left_mem_Icc.mpr C.time.le)] at he
  exact he

/-- The graph speed is the X derivative of this real even potential,
at fixed time. X denotes physical horizontal distance. -/
def HasEvenPrimitive (C : Clock T) (speed : Time T → ℝ → domain ε → ℂ) : Prop :=
  ∀ t, ∃ H : ℝ → domain ε → ℝ, (∀ X y, H (-X) (reflect y) = H X y) ∧
    ∀ X y, HasDerivAt (fun z => (H z y : ℂ)) (speed t (C.scale t * X) y) X

theorem HasEvenPrimitive.odd {speed : Time T → ℝ → domain ε → ℂ}
    (h : HasEvenPrimitive C speed) (t : Time T) (x : ℝ) (y : domain ε) :
    (speed t x y).im = 0 ∧ speed t (-x) (reflect y) = -speed t x y := by
  obtain ⟨H,he,hd⟩ := h t
  obtain ⟨X,rfl⟩ : ∃ X : ℝ, x = C.scale t * X :=
    ⟨x/C.scale t, (mul_div_cancel₀ x (C.pos t).ne').symm⟩
  constructor
  · have hi := Complex.imCLM.hasFDerivAt.comp_hasDerivAt X (hd X y)
    change HasDerivAt (fun _ : ℝ => (0:ℝ)) (speed t (C.scale t*X) y).im X at hi
    exact hi.unique (hasDerivAt_const _ _)
  · have hn := (hd (-X) (reflect y)).scomp X (hasDerivAt_id' X).neg
    have he' (z : ℝ) := he z y
    simp only [Function.comp_def, he', mul_neg, neg_one_smul] at hn
    simpa only [neg_neg] using congrArg Neg.neg (hn.unique (hd X y))


variable {F u : C.Paths G (domain ε) m}
  {P : C.Paths G (domain ε) m → C.Paths G (domain ε) m}

def speed (F v : C.Paths G (domain ε) m) (t : Time T) (x : ℝ) (y : domain ε) :=
  evaluation G C.weights m x t y F + coordCLM (domain ε) m 0 y (dx v x t)

theorem realOdd_step (h : HasEvenPrimitive C (speed F (P u))) : RealOdd (step F P u) := by
  let f := fun (x : ℝ) (y : domain ε) (t : Time T) =>
    evaluation G C.weights m x t y (step F P u)
  have hd (x : ℝ) (y : domain ε) (t : Time T) :
      HasDerivWithinAt (fun s => f x y (C.clip s)) (speed F (P u) t x y)
        (Icc 0 T) t.val := eval_dt F u P x t y
  have h₀ (x : ℝ) (y : domain ε) : f x y C.start = 0 := step_initial F u P x y
  intro t x y
  constructor
  · have hi (s : Time T) :
        HasDerivWithinAt (fun r => (f x y (C.clip r)).im) 0 (Icc 0 T) s.val := by
      have hi := Complex.imCLM.hasFDerivAt.comp_hasDerivWithinAt s.val (hd x y s)
      exact hi.congr_deriv (h.odd s x y).1
    have ht := constant_time C (f := fun r => (f x y r).im) hi t
    rwa [h₀, Complex.zero_im] at ht
  · have ho (s : Time T) : HasDerivWithinAt
        (fun r => f (-x) (reflect y) (C.clip r) + f x y (C.clip r))
          0 (Icc 0 T) s.val := by
      refine ((hd (-x) (reflect y) s).add (hd x y s)).congr_deriv ?_
      rw [(h.odd s x y).2, neg_add_cancel]
    have ht := constant_time C (f := fun r => f (-x) (reflect y) r + f x y r) ho t
    rw [h₀, h₀, add_zero] at ht
    exact eq_neg_of_add_eq_zero_left ht

theorem solution_realOdd {r : ℝ} (h : HalfStep (step F P) r)
    (he : ∀ u, RealOdd u → ‖u‖ ≤ r → HasEvenPrimitive C (speed F (P u))) :
    RealOdd h.solution :=
  h.invariant RealOdd.closed RealOdd.zero (fun u hu h' => realOdd_step (he u hu h'))

end GsqgSingular.SlowGraph.Clock

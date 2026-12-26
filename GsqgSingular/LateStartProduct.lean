/- Jianuo Xu, CC BY 4.0. -/
module

public import GsqgSingular.LateStartKernel
public import GsqgSingular.LateStartLayer
public import GsqgSingular.LateLipschitzShear

@[expose] public section

/-!
# Multiplication on one closed time interval
-/

noncomputable section
set_option synthInstance.maxHeartbeats 150000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1000000
open Set Real
open scoped ENNReal
namespace GsqgSingular.LateStart
open Horizontal Horizontal.VerticalJet Horizontal.Capped LateGraph
open Propagator (StripProfile)
open LateLipschitz (pair bilinear negative)
open YoungStrip (eval)

variable {P : Moving} {G : Grid} {ε K L R α : ℝ} {φ : ℝ → ℝ} {m : ℕ} {U : Set ℝ}
    {E : Set ℝ} [CompactSpace E]

def productCost (m : ℕ) := ((m:ℝ)+1) * 2^m

theorem productCost_nonneg (m : ℕ) : 0 ≤ productCost m := by unfold productCost; positivity

section
variable {T : Type*} [TopologicalSpace T] [CompactSpace T] {W : Weights T} {J : ℝ≥0∞}

theorem value_clock (β : C(T,ℂ)) (u : Space G J W E m) (x : ℝ) (t : T) (y : E) :
    eval G J W m x t y ((clock G J W E m β).map u) = β t * eval G J W m x t y u := by
  have h : synth G J W E m x t ((clock G J W E m β).map u) =
      β t • synth G J W E m x t u := by
    refine (synth_hasSum _ x t).unique (((synth_hasSum u x t).const_smul (β t)).congr_fun ?_)
    intro j
    rw [Capped.wave,Capped.wave,clock_coeff,smul_comm]
  rw [YoungStrip.eval,ContinuousLinearMap.comp_apply,h,map_smul,smul_eq_mul]
  rfl

end

namespace Window
variable (c : Window P U R) (S : P.Stretch)
    (w : StripProfile α ε φ) (hr : P.r₀ ≤ 1) (B : C(P.Time,ℝ))

theorem ordinary_eval (u : P.Paths G K E m) (x : ℝ) (t : P.Time) (y : E) :
    eval G (ENNReal.ofReal K) (c.weights S.plain) m x t y (c.ordinary S u) =
      eval G (ENNReal.ofReal K) P.W m x (c.time t) y u := by
  unfold YoungStrip.eval
  rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply]
  apply congrArg
  refine (synth_hasSum _ x t).unique ((synth_hasSum u x (c.time t)).congr_fun ?_)
  intro j
  exact congrArg (fun a => phase G j x • a) (c.ordinary_coeff S u j t)


theorem eval_ext {W : Weights P.Time} {u v : Space G (ENNReal.ofReal K) W (domain ε) m}
    (h₀ : 0 < ε) (hε : ε ≤ 1/10)
    (h : ∀ x t y, eval G (ENNReal.ofReal K) W m x t y u = eval G (ENNReal.ofReal K) W m x t y v) :
    u = v := by
  obtain ⟨hl,hd⟩ := domain_geometry h₀ hε
  refine Capped.ext_synth fun x t => ?_
  apply coord_zero_injective _ m hl hd
  exact ContinuousMap.ext (h x t)

theorem pair_identity (u v : P.Paths G K (domain ε) m) :
    (clock G (ENNReal.ofReal K) (c.weights S.plain) (domain ε) m (c.multiplier S)).map
      (c.ordinary S (pair w hr u v)) =
      YoungStrip.multiply 1 (domain_geometry w.width w.thin).1 (domain_geometry w.width w.thin).2
        (c.plain_cap S) (c.ordinary S u) (fun _ =>
          (clock G (ENNReal.ofReal K) (c.weights S.plain) (domain ε) m
            (c.multiplier S)).map (c.ordinary S v)) := by
  refine eval_ext w.width w.thin fun x t y => ?_
  rw [value_clock,YoungStrip.eval_multiply,value_clock,ordinary_eval,ordinary_eval,ordinary_eval,
    LateLipschitz.pair,YoungStrip.eval_multiply,pow_one,pow_one,mul_left_comm]


theorem view_pair (u v : P.Paths G K (domain ε) m) :
    ‖c.view S (pair w hr u v)‖ ≤ productCost m * ‖c.ordinary S u‖ * ‖c.view S v‖ := by
  rw [← c.clock_norm_eq S, c.pair_identity S w hr, ← c.clock_norm_eq S]
  obtain ⟨hl,hd⟩ := domain_geometry w.width w.thin
  let M := YoungStrip.multiply (G := G) (K := ENNReal.ofReal K) 1 hl hd
    (c.plain_cap S) (c.ordinary S u)
  let z := (clock G (ENNReal.ofReal K) (c.weights S.plain) (domain ε) m
    (c.multiplier S)).map (c.ordinary S v)
  have hb : ‖M‖ ≤ productCost m * ‖c.ordinary S u‖ := by
    simpa only [productCost,Nat.cast_one,one_add_one_eq_two] using
      (YoungStrip.multiply_norm 1 hl hd (c.plain_cap S) (c.ordinary S u))
  have hm := M.le_opNorm (fun _ => z)
  rw [Fin.prod_univ_one] at hm
  exact hm.trans (mul_le_mul_of_nonneg_right hb (norm_nonneg _))

theorem slice_pair (hs : inScale S U L) (u v : P.Paths G K (domain ε) m) :
    P.sliceMass U (pair w hr u v) ≤
      (L^m)^2 * productCost m * ‖c.ordinary S u‖ * P.sliceMass U v := by
  have hp := c.pos
  have hl := zero_lt_one.trans_le hs.1
  have hm := (c.view_pair S w hr u v).trans (mul_le_mul_of_nonneg_left
    (c.view_le S hs.1 hs.2.1 v) (mul_nonneg (productCost_nonneg _) (norm_nonneg _)))
  exact (c.le_view S hs.1 hs.2.2 _).trans
    ((mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ L^m/R)).trans_eq
      (by field_simp))


theorem slice_bilinear (hs : inScale S U L) {M : ℝ} (hM : 0 ≤ M)
    (hb : ∀ t : P.Time, (t:ℝ) ∈ U → |B t| ≤ M) (u v : P.Paths G K (domain ε) m) :
    P.sliceMass U (bilinear w hr B u v) ≤
      M * ((L^m)^2 * productCost m * ‖c.ordinary S u‖ * P.sliceMass U v) := by
  refine (c.toClip.slice_clock (negative B) hM ?_ _).trans
    (mul_le_mul_of_nonneg_left (c.slice_pair S w hr hs u v) hM)
  intro t ht
  change ‖-(B t:ℂ)‖ ≤ M
  rw [norm_neg,Complex.norm_real,Real.norm_eq_abs]
  exact hb t ht

include c

theorem cross (hs : inScale S U L) {M : ℝ} (hM : 0 ≤ M)
    (hb : ∀ t : P.Time, (t:ℝ) ∈ U → |B t| ≤ M) (f v : P.Paths G K (domain ε) m) :
    P.sliceMass U (bilinear w hr B f v) ≤
      M * ((L^m)^2 * productCost m * ‖S.toPlain f‖ * P.sliceMass U v) := by
  have hp := productCost_nonneg m
  exact (c.slice_bilinear S w hr B hs hM hb f v).trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (c.ordinary_le S f)
      (by positivity)) (slice_nonneg ..)) hM)


theorem self (hs : inScale S U L) {M : ℝ} (hM : 0 ≤ M)
    (hb : ∀ t : P.Time, (t:ℝ) ∈ U → |B t| ≤ M) (v : P.Paths G K (domain ε) m) :
    P.sliceMass U (bilinear w hr B v v) ≤
      R * (M * ((L^m)^3 * productCost m * (P.sliceMass U v)^2)) := by
  have hp := productCost_nonneg m
  have h := (c.ordinary_le_view S v).trans (c.view_le S hs.1 hs.2.1 v)
  exact (c.slice_bilinear S w hr B hs hM hb v v).trans
    ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (L^m)^2 * productCost m))
      (slice_nonneg U v)) hM).trans_eq (by ring))

end Window
end GsqgSingular.LateStart

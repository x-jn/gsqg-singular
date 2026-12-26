/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.PreparedYoungMasks
public import GsqgSingular.LateGraphClock

@[expose] public section

/-!
# A change of clock from the slow graph to the packet

One extra fixed horizontal radius pays for the ordinary packet norm.
The construction keeps all vertical coordinates and the mean.
-/

noncomputable section
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 700000

open Set Real Filter
open scoped Topology ENNReal

namespace GsqgSingular.PreparedYoung
open Horizontal Horizontal.VerticalJet Horizontal.Capped
open LateGraph (Moving)
open YoungStrip (eval)

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [CompactSpace X] [CompactSpace Y] {U : Weights X} {V : Weights Y}
  {G : Grid} {κ J : ℝ≥0∞} {E : Set ℝ} [CompactSpace E]
  {m : ℕ} {R b M : ℝ}

def analyticRow (R k : ℝ) (v : C(X,Jet E m)) : ℝ :=
  ⨆ t, Real.exp (R*|k|) * ‖v t‖

theorem analyticRow_le (R k : ℝ) (v : C(X,Jet E m)) (t : X) :
    Real.exp (R*|k|) * ‖v t‖ ≤ analyticRow R k v :=
  le_ciSup (show BddAbove (Set.range (fun x => Real.exp (R*|k|) * ‖v x‖)) from
    ⟨Real.exp (R*|k|) * ‖v‖,forall_mem_range.mpr fun x =>
      mul_le_mul_of_nonneg_left (v.norm_coe_le_norm x) (Real.exp_pos _).le⟩) t

theorem analyticRow_nonneg [Nonempty X] (R k : ℝ) (v : C(X,Jet E m)) :
    0 ≤ analyticRow R k v :=
  le_trans (by positivity) (analyticRow_le R k v (Classical.arbitrary X))

def Rows (R M : ℝ) (u : Space G κ U E m) : Prop :=
  Summable (fun j => analyticRow R (G.freq j) (Horizontal.Capped.coeff u j)) ∧
  (∑' j, analyticRow R (G.freq j) (Horizontal.Capped.coeff u j)) ≤ M

def Reserve (V : Weights Y) (m : ℕ) (R b : ℝ) : Prop :=
  0 < b ∧ ∀ t, b ≤ V.w t ∧ V.ω t ≤ 1 ∧ V.ρ t + m ≤ R


theorem Reserve.row [Nonempty X] (h : Reserve V m R b) (τ : C(Y,X))
    (J : ℝ≥0∞) (k : ℝ) (v : C(X,Jet E m)) :
    weight V J k (v.comp τ) ≤ b⁻¹ * analyticRow R k v := by
  have hb := h.1
  have hp := analyticRow_nonneg R k v
  refine Weights.envelope_le _ _ _ (by positivity) fun t => ?_
  obtain ⟨ht,h₁,h₂⟩ := h.2 t
  have hw : P (V.ω t) k ≤ exp |k| := by
    unfold P
    linarith only [mul_le_of_le_one_left (abs_nonneg k) h₁,Real.add_one_le_exp |k|]
  have hA := (A_le (V.ω_pos t).le k (v (τ t))).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (P_nonneg (V.ω_pos t).le k) hw m)
      (norm_nonneg _))
  have he : exp (V.ρ t * height J k) * exp |k| ^ m ≤ exp (R*|k|) := by
    rw [← Real.exp_natCast_mul,← Real.exp_add,Real.exp_le_exp]
    exact (add_le_add (mul_le_mul_of_nonneg_left (height_le J k) (V.ρ_nonneg t)) le_rfl).trans
      (by rw [← add_mul]; exact mul_le_mul_of_nonneg_right h₂ (abs_nonneg _))
  rw [factor_eq]
  change exp _ / V.w t * A (V.ω t) k (v (τ t)) ≤ _
  calc
    _ ≤ exp (V.ρ t * height J k) / b * (exp |k| ^ m * ‖v (τ t)‖) :=
      mul_le_mul (div_le_div_of_nonneg_left (exp_pos _).le hb ht) hA
        (A_nonneg (V.ω_pos t).le _ _) (by positivity)
    _ = b⁻¹ * (exp (V.ρ t * height J k) * exp |k| ^ m * ‖v (τ t)‖) := by
      rw [div_eq_mul_inv]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_right he (norm_nonneg _)).trans (analyticRow_le _ _ _ _))
        (inv_nonneg.mpr hb.le)


variable {u : Space G κ U E m} {v : Space G J V E m}

def Reclock (τ : C(Y,X)) (u : Space G κ U E m) (v : Space G J V E m) : Prop :=
  ∀ j, Horizontal.Capped.coeff v j = (Horizontal.Capped.coeff u j).comp τ

theorem Rows.produce [Nonempty X] (h : Rows R M u) (hV : Reserve V m R b)
    (τ : C(Y,X)) (J : ℝ≥0∞) :
    ∃ v : Space G J V E m, Reclock τ u v := by
  have hv : Capped.Finite G J V (fun j => (Horizontal.Capped.coeff u j).comp τ) :=
    Summable.of_nonneg_of_le (fun _ => weight_nonneg ..)
      (fun _ => hV.row τ _ _ _) (h.1.mul_left b⁻¹)
  exact ⟨hv.toSpace,fun j => by rw [Capped.Finite.coefficient]⟩

theorem Reclock.norm_le [Nonempty X] {τ : C(Y,X)} (e : Reclock τ u v)
    (h : Rows R M u) (hV : Reserve V m R b) :
    ‖v‖ ≤ b⁻¹ * M := by
  refine le_trans (hasSum_le ?_ (hasSum_weight v) (h.1.hasSum.mul_left b⁻¹))
    (mul_le_mul_of_nonneg_left h.2 (inv_nonneg.mpr hV.1.le))
  intro j
  rw [e j]
  exact hV.row τ _ _ _

theorem Reclock.synth_eq {τ : C(Y,X)} (e : Reclock τ u v) (x : ℝ) (t : Y) :
    synth G J V E m x t v = synth G κ U E m x (τ t) u := by
  have hh : wave v x t = wave u x (τ t) := by
    funext j
    rw [wave,wave,e j]
    rfl
  have hs := synth_hasSum v x t
  rw [hh] at hs
  exact hs.unique (synth_hasSum u _ _)

theorem Reclock.eval_eq {τ : C(Y,X)} (e : Reclock τ u v) (x : ℝ) (t : Y) (y : E) :
    eval G J V m x t y v = eval G κ U m x (τ t) y u :=
  congrArg (coordCLM E m 0 y) (e.synth_eq x t)

theorem Reclock.mean {τ : C(Y,X)} (e : Reclock τ u v) (h : Horizontal.Capped.coeff u 0 = 0) :
    Horizontal.Capped.coeff v 0 = 0 := by
  rw [e 0,h]
  rfl


theorem Reserve.moving (P : Moving) (hR : P.base + m ≤ R) :
    Reserve P.W m R P.re := by
  refine ⟨P.re_pos,fun t => ⟨?_,le_rfl,?_⟩⟩
  · exact P.r_mono (le_max_right _ _)
  exact (add_le_add (P.radius_bounds t).2 le_rfl).trans hR

omit [CompactSpace Y] in
theorem Reserve.ordinary {K ρ : ℝ} (a : LateGraph.Admissible V K ρ)
    (hw : ∀ t, V.w t = 1) (hR : ρ + m ≤ R) : Reserve V m R 1 :=
  ⟨zero_lt_one,fun t => ⟨(hw t).ge,a.scale t,(add_le_add (a.strip t) le_rfl).trans hR⟩⟩

end GsqgSingular.PreparedYoung


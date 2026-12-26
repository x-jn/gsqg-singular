module

public import GsqgSingular.HyperplaneTiny

@[expose] public section

/-!
# Principal wave in the energy space

A nonzero terminal projection and the initial line determine the wave
uniquely. The late reference path is a true eigenline of the zero-shear
flow, while the compared path solves the moving equation exactly.
-/

noncomputable section
namespace GsqgSingular.Hyperplane

open MeasureTheory Filter Set GsqgSingular.Propagator

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {a e b t N κ h r₀ C η : ℝ}

namespace Evolution

variable {S : Evolution E a t b} {P : E →L[ℝ] E} {Y x : E}

/-- The actual homogeneous selected solution. The normalization of x
can be chosen after the frozen eigenspace has been computed. -/
def wave (S : Evolution E a t b) (Y x : E) (r₀ : ℝ) : ℝ → E :=
  S.selected Y (bracket S.J Y (r₀ • x)) (F := 0) intervalIntegrable_const

structure Principal (S : Evolution E a t b) (P : E →L[ℝ] E) (Y x : E) (r₀ : ℝ)
    (X : ℝ → E) : Prop where
  orbit : S.Orbit 0 X
  line : ∃ c : ℝ, X a = c • S.J.op (S.auxiliary Y a)
  terminal : P (X t) = r₀ • x

omit [CompleteSpace E] in
theorem terminal_iff (hp : ∀ z, P z = 0 ↔ bracket S.J Y z = 0)
    (hx : P x = x) (z : E) :
    P z = r₀ • x ↔ bracket S.J Y z = bracket S.J Y (r₀ • x) := by
  have hm := hp (z - r₀ • x)
  rwa [map_sub, map_smul,hx,sub_eq_zero,bracket,inner_sub_right,sub_eq_zero] at hm

theorem principal (hat : a ≤ t) (hy : Y ≠ 0)
    (hp : ∀ z, P z = 0 ↔ bracket S.J Y z = 0) (hx : P x = x) (r₀ : ℝ) :
    S.Principal P Y x r₀ (S.wave Y x r₀) :=
  ⟨S.selected_orbit hat _ _ _, S.selected_line hat _ _ _,
    (terminal_iff hp hx _).mpr (S.selected_terminal hat hy _ _)⟩

theorem Principal.unique {X : ℝ → E} (v : S.Principal P Y x r₀ X)
    (hat : a ≤ t) (hy : Y ≠ 0) (hp : ∀ z, P z = 0 ↔ bracket S.J Y z = 0) (hx : P x = x) :
    EqOn X (S.wave Y x r₀) (Icc a t) :=
  selected_unique hat hy intervalIntegrable_const v.orbit ((terminal_iff hp hx _).mp v.terminal) v.line

end Evolution

variable {S : Evolution (Pair E) a 0 b} {P A : Pair E →L[ℝ] Pair E} {Y x : Pair E}
variable {hL : ContinuousOn (fun _ => A) (Icc e 0)}

omit [InnerProductSpace ℝ E] [CompleteSpace E] in
theorem StarSource.zero (κ : ℝ) (ρ : ℝ → ℝ) (e t : ℝ) :
    StarSource (E := E) κ ρ e t 0 0 := by
  refine ⟨intervalIntegrable_const,Eventually.of_forall ?_⟩
  intro r _
  simp [star]

theorem Perturbation.eigenline (he : e ∈ Icc a 0)
    (w : Perturbation (S.restrict he.1 le_rfl) hL P κ (radius h r₀) C η)
    (hx : A x = h • x) :
    ∃ Z : ℝ → Pair E,
      (S.restrict he.1 le_rfl).Orbit 0 Z ∧
      (∀ r ∈ Icc e 0, ‖Z r - radius h r₀ r • x‖ ≤ 2 * C * η * ‖x‖ * radius h r₀ r) ∧
      P (Z 0 - r₀ • x) = 0 ∧ ‖Z e‖ ≤ 2 * ‖x‖ * radius h r₀ e := by
  let W r := flow hL e r (radius h r₀ e • x)
  have he' := left_mem_Icc.mpr he.2
  have hW : Propagator.Solves (fun _ => A) 0 e 0 e (W e) W := by
    have hWe : W e = radius h r₀ e • x := flow_self hL he' _
    rw [hWe]
    exact flow_solves hL he' _
  have hw (r : ℝ) (hr : r ∈ Icc e 0) : W r = radius h r₀ r • x := by
    unfold W
    rw [map_smul,flow_eigen hL hx he' hr,
      smul_smul,mul_comm,radius_shift]
  have hb (r : ℝ) (hr : r ∈ Icc e 0) : ‖W r‖ = ‖x‖ * radius h r₀ r := by
    rw [hw r hr,norm_smul,Real.norm_eq_abs,abs_of_pos (w.pos _ hr),mul_comm]
  obtain ⟨Z,hZ,hz,_,ht⟩ := w.with_reference (StarSource.zero _ _ _ _) le_rfl hW
    (norm_nonneg x) (fun r hr => (hb _ hr).le)
  have hz' (r : ℝ) (hr : r ∈ Icc e 0) :
      ‖Z r - W r‖ ≤ 2 * C * η * ‖x‖ * radius h r₀ r := by
    simpa only [zero_add,← mul_assoc] using hz _ hr
  refine ⟨Z,hZ,fun r hr => by rw [← hw r hr]; exact hz' _ hr,?_,?_⟩
  · simpa only [hw 0 (right_mem_Icc.mpr he.2), radius, mul_zero, Real.exp_zero,mul_one] using ht
  · refine (norm_le_norm_sub_add _ (W e)).trans ?_
    rw [hb e he']
    have hu : 2 * C * η ≤ 1 := by linarith only [w.small]
    have hd := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hu (norm_nonneg x))
      (w.pos e he').le
    linarith only [hz' _ he',hd]

/-- Comparison on a double late window, retaining separately the error
from the earlier interval and the error from the frozen approximation. -/
theorem wave_raw (he : e ∈ Icc a 0) (hB : S.Bounds N) (hy : Y ≠ 0)
    (ht : S.NonnegOnPlane 0 Y) (hp : ∀ z, P z = 0 ↔ bracket S.J Y z = 0)
    (w : Perturbation (S.restrict he.1 le_rfl) hL P κ (radius h r₀) C η)
    (hx : A x = h • x) :
    let X := S.wave Y x r₀
    let B := startFactor b N
    let R := Real.sqrt (factor b N)
    (∀ r ∈ Icc a e, ‖X r‖ ≤ 2 * B * ‖x‖ * radius h r₀ e) ∧
    (∀ r ∈ Icc e 0, ‖X r - radius h r₀ r • x‖ ≤
      2 * C * η * ‖x‖ * radius h r₀ r + 2 * R * (B + 1) * ‖x‖ * radius h r₀ e) := by
  intro X B R
  have hat := he.1.trans he.2
  obtain ⟨Z,hZ,hz,hproj,hze⟩ := w.eigenline he hx
  let z := bracket S.J Y (r₀ • x)
  have hi : IntervalIntegrable (0 : ℝ → Pair E) volume a 0 := intervalIntegrable_const
  have hX : S.Orbit 0 X := S.selected_orbit hat _ _ hi
  have hline : ∃ c : ℝ, X a = c • S.J.op (S.auxiliary Y a) := S.selected_line hat _ _ hi
  have hmatch : bracket S.J Y (X 0) = bracket S.J Y (Z 0) := by
    have hb := (hp _).mp hproj
    rw [bracket,inner_sub_right,sub_eq_zero] at hb
    exact (S.selected_terminal hat hy z hi).trans hb.symm
  have hY := S.auxiliary_orbit hat Y
  have h₀ := S.auxiliary_final hat Y
  have hi' : IntervalIntegrable (0 : ℝ → Pair E) volume a e := intervalIntegrable_const
  have hearly (r : ℝ) (hr : r ∈ Icc a e) : ‖X r‖ ≤ 2 * B * ‖x‖ * radius h r₀ e := by
    have h₁ := Evolution.early_bound hB hY (by rwa [h₀]) (by rwa [h₀]) hX hline he hi' hZ
      (by rwa [h₀]) hr
    simp only [Pi.zero_apply,norm_zero,intervalIntegral.integral_zero,add_zero] at h₁
    refine (h₁.trans (mul_le_mul_of_nonneg_left hze (startFactor_nonneg hB.pos N))).trans_eq ?_
    change B * _ = _
    ring
  refine ⟨hearly,?_⟩
  intro r hr
  have h₁ := Evolution.comparison (hB.restrict he.1 le_rfl) (hX.restrict he.1 le_rfl he.2)
    hZ (Y := fun _ => Y) ht hmatch hr
  have h₂ := h₁.trans (mul_le_mul_of_nonneg_left
    (add_le_add (hearly e (right_mem_Icc.mpr he.1)) hze) (Real.sqrt_nonneg _))
  refine (norm_sub_le_norm_sub_add_norm_sub _ (Z r) _).trans ?_
  rw [add_comm (2 * C * η * ‖x‖ * radius h r₀ r)]
  refine add_le_add (h₂.trans_eq ?_) (hz r hr)
  change R * _ = _
  ring

end GsqgSingular.Hyperplane

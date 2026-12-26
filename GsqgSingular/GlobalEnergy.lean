/- Jianuo Xu, CC BY 4.0. -/
module

public import GsqgSingular.GlobalEnergyScales
public import GsqgSingular.GlobalEnergyLayer
public import GsqgSingular.GlobalEnergyUnforced
public import GsqgSingular.GlobalEnergySegment

@[expose] public section

/-!
# Global scaled H⁶ stability with finitely many jumps

Each piece uses its own elapsed time. The values at time zero of the
piece after the last evolution give the final right trace. Only the
error profile may jump, while the true solution and the energy scale
must have matching traces. The cutoff and the growth bounds may
depend on the piece. The assumption on the exterior velocity is
restricted to positive-order spatial derivatives on the error support.
-/

noncomputable section
open MeasureTheory Set
open scoped Real ContDiff
namespace GsqgSingular.GlobalEnergy
open UniformDecay FourierDeriv

/-- Data only, with no evolution or estimate fields. -/
structure Piece where
  q : Path
  G : Path
  r : Path
  X : Velocity
  χ : Path
  d : ℝ → ℝ
  S : ℝ
  κ : ℝ
  H : ℝ
  B : ℝ

namespace Piece

def error (p : Piece) (t : ℝ) : ℝ := size (p.d t) (p.q t - p.G t)
def cost (p : Piece) : ℝ := ∫ t in (0 : ℝ)..p.S, size (p.d t) (p.r t)
def exponent (p : Piece) : ℝ := p.κ * p.S
def jump (p p' : Piece) : ℝ := size (p.d p.S) (p'.G 0 - p.G p.S)

theorem cost_nonneg (p : Piece) (hS : 0 ≤ p.S) : 0 ≤ p.cost :=
  intervalIntegral.integral_nonneg hS fun _ _ => size_nonneg _ _

theorem trace {p p' : Piece} (hδ : 0 < p.d p.S)
    (hq : Regular p.S p.q) (hG : FiniteTime.ClassicalPath p.S p.G (time p.S p.G))
    (hs : FinReg 6 (p'.G 0))
    (ht : p'.d 0 = p.d p.S ∧ p'.q 0 = p.q p.S) :
    p'.error 0 ≤ p.error p.S + p.jump p' := by
  have h := right_mem_Icc.mpr hq.positive.le
  unfold error jump
  rw [ht.1, ht.2]
  exact finite_trace hδ (hq.slice h) ((hG.1 _ h).mono (by decide)) hs

end Piece

variable {α a M D : ℝ} {N : ℕ} {P : ℕ → Piece}

/-- All assumptions are on the true and comparison equations, scalar
budgets, profiles and exterior field. The integer N+1 counts the
evolution intervals. The estimate includes both traces of every jump.
For a rotated square of arbitrary positive width take D = Cut.shape
and discharge the cutoff condition by Cut.valid_square. -/
theorem global_stability (hα : 1 < α) (hu : α < 2) (ha : 0 ≤ a) (hM : 0 < M)
    (hH : ∀ i < N+1, 0 ≤ (P i).H) (hB : ∀ i < N+1, 0 ≤ (P i).B)
    (hκ : ∀ i < N+1, 0 ≤ (P i).κ)
    (hq : ∀ i < N+1, Regular (P i).S (P i).q)
    (hG : ∀ i < N+1, FiniteTime.ClassicalPath (P i).S (P i).G (time (P i).S (P i).G))
    (hs : ∀ i < N+1, FinReg 6 ((P (i+1)).G 0))
    (ht : ∀ i < N+1, (P (i+1)).d 0 = (P i).d (P i).S ∧
      (P (i+1)).q 0 = (P i).q (P i).S)
    (hd : ∀ i < N+1, ContinuousOn (P i).d (Icc 0 (P i).S))
    (hδ : ∀ i < N+1, ∀ t ∈ Icc 0 (P i).S, 0 < (P i).d t)
    (h₁ : ∀ i < N+1, ∀ t ∈ Ioo 0 (P i).S, (P i).d t ≤ 1)
    (hrc : ∀ i < N+1, IntegrableOn (fun t => size ((P i).d t) ((P i).r t)) (Icc 0 (P i).S))
    (hr : ∀ i < N+1, ∀ t ∈ Ioo 0 (P i).S, FinReg 6 ((P i).r t))
    (hχ : ∀ i < N+1, ∀ t ∈ Ioo 0 (P i).S, Cut.Valid D ((P i).χ t))
    (hv : ∀ i < N+1, ∀ t ∈ Ioo 0 (P i).S, ContDiff ℝ ∞ ((P i).X t) ∧
      Periodic ((P i).X t) ∧ divergence ((P i).X t) = 0)
    (hm : ∀ i < N+1, ∀ t ∈ Ioo 0 (P i).S, ∀ axis,
      Margin ((P i).d t) (exterior ((P i).d t) ((P i).X t) axis)
        ((P i).q t - (P i).G t) (P i).H)
    (hb : ∀ i < N+1, ∀ t ∈ Ioo 0 (P i).S, SupBound ((P i).d t) 7 ((P i).G t) (P i).B)
    (htr : ∀ i < N+1, ∀ t ∈ Ioo 0 (P i).S, ∀ x,
      time (P i).S (P i).q t x + fderiv ℝ ((P i).q t) x
        (active α a ((P i).X t) ((P i).q t) x) = 0)
    (hres : ∀ i < N+1, ∀ t ∈ Ioo 0 (P i).S, ∀ x,
      time (P i).S (P i).G t x + fderiv ℝ ((P i).G t) x
        (Cut.modelVelocity α a ((P i).X t) ((P i).χ t) ((P i).q t) ((P i).G t) x) =
          (P i).r t x)
    (hg : ∀ i < N+1, ∀ t ∈ Ioo 0 (P i).S, ∃ s, HasDerivAt (P i).d s t ∧
      growth (factor α a ((P i).d t)) (Cut.constant α D) (P i).H 16 (P i).B +
        5 * |s / (P i).d t| ≤ (P i).κ)
    (hbudget : (P 0).error 0 +
      ∑ i ∈ Finset.range (N+1), ((P i).cost + (P i).jump (P (i+1))) ≤ Real.exp (-30 * M))
    (hlog : ∑ i ∈ Finset.range (N+1), (P i).exponent ≤ 10 * M) :
    (∀ i ≤ N+1, (P i).error 0 ≤ Real.exp (-20 * M)) ∧
    (∀ i < N+1, ∀ t ∈ Icc 0 (P i).S, (P i).error t ≤ Real.exp (-20 * M)) := by

  let y := fun i => (P i).error 0
  let c := fun i => (P i).exponent
  let r := fun i => (P i).cost
  let j := fun i => (P i).jump (P (i+1))
  have hc (i : ℕ) (hi : i < N+1) : 0 ≤ c i :=
    mul_nonneg (hκ i hi) (hq i hi).positive.le
  have hcost (i : ℕ) (hi : i < N+1) : 0 ≤ r i :=
    (P i).cost_nonneg (hq i hi).positive.le
  have hj (i : ℕ) (_ : i < N+1) : 0 ≤ j i := size_nonneg _ _
  obtain ⟨he,he'⟩ := exponential_budget (y := y) (r := r) (j := j) (c := c) (N := N+1)
    hM hbudget hlog
  have hpiece (i : ℕ) (hi : i < N+1)
      (hsm : (y i + r i) * Real.exp (c i) < 1) (s : ℝ) (hs' : s ∈ Icc 0 (P i).S) :
      (P i).error s ≤ (y i + r i) * Real.exp (c i) := by
    exact finite_comparison (X := (P i).X) (r := (P i).r) (d := (P i).d) (χ := (P i).χ)
      hα hu ha (hH i hi) (hB i hi) (hκ i hi) (hq i hi) (hG i hi)
      (hd i hi) (hδ i hi) (h₁ i hi) (hrc i hi) (fun _ _ => le_rfl) (hr i hi) (hχ i hi)
      (hv i hi) (hm i hi) (hb i hi) (htr i hi) (hres i hi) (hg i hi) hsm hs'
  have hstep (i : ℕ) (hi : i < N+1) (hsm : (y i + r i) * Real.exp (c i) < 1) :
      y (i+1) ≤ (y i + r i) * Real.exp (c i) + j i := by
    have h := right_mem_Icc.mpr (hq i hi).positive.le
    exact (Piece.trace (p := P i) (p' := P (i+1)) (hδ i hi _ h)
      (hq i hi) (hG i hi) (hs i hi) (ht i hi)).trans
      (add_le_add (hpiece i hi hsm _ h) le_rfl)
  obtain ⟨hl,hs'⟩ := finite_budget (y := y) (size_nonneg _ _) hc hcost hj
    (he.trans_lt he') hstep
  refine ⟨fun i hi => (hl i hi).trans he, ?_⟩
  intro i hi t h
  have h₀ := (hs' i hi).trans he
  exact (hpiece i hi (h₀.trans_lt he') t h).trans h₀

open Scales

/-- Set the three numerical bounds while leaving all actual fields,
equations, durations, jumps and widths unchanged. -/
def Piece.atScale (p : Piece) (b β c : ℝ) (j : ℕ) : Piece :=
  { p with H := c * Scales.H b j, B := Q b j ^ β, κ := Q b j ^ (β+4) }

/-- The H⁶ estimate on the prescribed cascade scales. The first
logarithmic scale b may be chosen once for all j. Under the stated
bounds the exponent m ≥ β+5 already suffices. -/
theorem scaled_stability {b c β m : ℝ} {j : ℕ}
    (hα : 1 < α) (hu : α < 2) (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hb₀ : 40 ≤ b) (hp : prefactor α D c ≤ b) (hβ : 0 ≤ β) (hm₀ : β+5 ≤ m)
    (hdur : ∑ i ∈ Finset.range (N+1), (P i).S ≤ T b)
    (hq : ∀ i < N+1, Regular (P i).S (P i).q)
    (hG : ∀ i < N+1, FiniteTime.ClassicalPath (P i).S (P i).G (time (P i).S (P i).G))
    (hs : ∀ i < N+1, FinReg 6 ((P (i+1)).G 0))
    (ht : ∀ i < N+1, (P (i+1)).d 0 = (P i).d (P i).S ∧
      (P (i+1)).q 0 = (P i).q (P i).S)
    (hd : ∀ i < N+1, ContinuousOn (P i).d (Icc 0 (P i).S))
    (hδ : ∀ i < N+1, ∀ t ∈ Icc 0 (P i).S, 0 < (P i).d t)
    (h₁ : ∀ i < N+1, ∀ t ∈ Ioo 0 (P i).S, (P i).d t ≤ 1)
    (hrc : ∀ i < N+1, IntegrableOn (fun t => size ((P i).d t) ((P i).r t)) (Icc 0 (P i).S))
    (hr : ∀ i < N+1, ∀ t ∈ Ioo 0 (P i).S, FinReg 6 ((P i).r t))
    (hχ : ∀ i < N+1, ∀ t ∈ Ioo 0 (P i).S, Cut.Valid D ((P i).χ t))
    (hv : ∀ i < N+1, ∀ t ∈ Ioo 0 (P i).S, ContDiff ℝ ∞ ((P i).X t) ∧
      Periodic ((P i).X t) ∧ divergence ((P i).X t) = 0)
    (hm : ∀ i < N+1, ∀ t ∈ Ioo 0 (P i).S, ∀ axis,
      Margin ((P i).d t) (exterior ((P i).d t) ((P i).X t) axis)
        ((P i).q t - (P i).G t) (c * H b j))
    (hb : ∀ i < N+1, ∀ t ∈ Ioo 0 (P i).S, SupBound ((P i).d t) 7 ((P i).G t) (Q b j ^ β))
    (htr : ∀ i < N+1, ∀ t ∈ Ioo 0 (P i).S, ∀ x,
      time (P i).S (P i).q t x + fderiv ℝ ((P i).q t) x
        (active α a ((P i).X t) ((P i).q t) x) = 0)
    (hres : ∀ i < N+1, ∀ t ∈ Ioo 0 (P i).S, ∀ x,
      time (P i).S (P i).G t x + fderiv ℝ ((P i).G t) x
        (Cut.modelVelocity α a ((P i).X t) ((P i).χ t) ((P i).q t) ((P i).G t) x) =
          (P i).r t x)
    (hν : ∀ i < N+1, ∀ t ∈ Ioo 0 (P i).S, factor α a ((P i).d t) ≤ 4 * H b j)
    (hg : ∀ i < N+1, ∀ t ∈ Ioo 0 (P i).S, ∃ s, HasDerivAt (P i).d s t ∧
      |s / (P i).d t| ≤ c * H b j)
    (hbudget : (P 0).error 0 + ∑ i ∈ Finset.range (N+1),
      ((P i).cost + (P i).jump (P (i+1))) ≤ Real.exp (-30 * Q b j ^ m)) :
    (∀ i ≤ N+1, (P i).error 0 ≤ Real.exp (-20 * Q b j ^ m)) ∧
    (∀ i < N+1, ∀ t ∈ Icc 0 (P i).S, (P i).error t ≤ Real.exp (-20 * Q b j ^ m)) := by
  let Y := fun i => (P i).atScale b β c j
  have hq₀ := Q_pos b j
  have hH₀ := H_pos b j
  refine global_stability (P := Y) (N := N) (M := Q b j ^ m) (D := D)
    hα hu ha (by positivity) (fun _ _ => mul_nonneg hc hH₀.le)
    (fun _ _ => Real.rpow_nonneg hq₀.le β) (fun _ _ => Real.rpow_nonneg hq₀.le (β+4))
    hq hG hs ht hd hδ h₁ hrc hr hχ hv hm hb htr hres ?_ hbudget
    (total_growth hb₀ hm₀ j (s := fun i => (P i).S) (N := N+1) hdur)
  intro i hi t h
  obtain ⟨s,hs',hlog⟩ := hg i hi t h
  have hν₀ : 0 ≤ factor α a ((P i).d t) :=
    mul_nonneg ha (Real.rpow_nonneg (hδ i hi t (Ioo_subset_Icc_self h)).le _)
  exact ⟨s,hs',growth_scale hα hb₀ hp hc hβ hν₀ (hν i hi t h) le_rfl hlog le_rfl⟩

/-- On a piecewise C¹ path with matching traces, the exponentially
small pointwise residual from gb:gres pays for the whole integral,
independently of the number and lengths of the subdivisions. -/
theorem budget_from_glue (hM : 256 ≤ M)
    (hS : ∀ i < N+1, 0 ≤ (P i).S)
    (hdur : ∑ i ∈ Finset.range (N+1), (P i).S ≤ M)
    (htrace : ∀ i < N+1, (P (i+1)).G 0 = (P i).G (P i).S)
    (hd : ∀ i < N+1, ∀ t ∈ Icc 0 (P i).S, 0 < (P i).d t)
    (hcost : ∀ i < N+1, ∀ t ∈ Icc 0 (P i).S, ((P i).d t)⁻¹ ≤ Real.exp M)
    (hi : FinReg 6 ((P 0).q 0 - (P 0).G 0))
    (hinit : SupBound ((P 0).d 0) 6 ((P 0).q 0 - (P 0).G 0) (Real.exp (-80*M)))
    (hrc : ∀ i < N+1, IntegrableOn (fun t => size ((P i).d t) ((P i).r t)) (Icc 0 (P i).S))
    (hr : ∀ i < N+1, ∀ t ∈ Icc 0 (P i).S, FinReg 6 ((P i).r t))
    (hb : ∀ i < N+1, ∀ t ∈ Icc 0 (P i).S,
      SupBound ((P i).d t) 6 ((P i).r t) (Real.exp (-80*M))) :
    (P 0).error 0 + ∑ i ∈ Finset.range (N+1), ((P i).cost + (P i).jump (P (i+1))) ≤
      Real.exp (-30 * M) := by
  have hn : 0 < N+1 := Nat.succ_pos _
  have ht := left_mem_Icc.mpr (hS 0 hn)
  have h₀ : (P 0).error 0 ≤ Real.exp (-40*M) :=
    small_size (hd 0 hn 0 ht) hM (hcost 0 hn 0 ht) hi hinit
  have hc (i : ℕ) (hi : i ∈ Finset.range (N+1)) :
      (P i).cost + (P i).jump (P (i+1)) ≤ (P i).S * Real.exp (-40*M) := by
    have hh := Finset.mem_range.mp hi
    have hi' : IntervalIntegrable (fun t => size ((P i).d t) ((P i).r t)) volume 0 (P i).S := by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le (hS i hh)]
      exact hrc i hh
    have hv := intervalIntegral.integral_mono_on (hS i hh) hi'
      (integrable_slab (hS i hh) (continuousOn_const (c := Real.exp (-40*M))))
      (fun t hu => small_size (hd i hh t hu) hM (hcost i hh t hu) (hr i hh t hu)
        (hb i hh t hu))
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hv
    rw [Piece.jump, htrace i hh, sub_self, size_zero, add_zero]
    exact hv
  have hs := Finset.sum_le_sum hc
  rw [← Finset.sum_mul] at hs
  have hx : 1 + M ≤ Real.exp (10*M) :=
    (show 1+M ≤ 10*M+1 by linarith).trans (Real.add_one_le_exp _)
  refine (add_le_add h₀ (hs.trans
    (mul_le_mul_of_nonneg_right hdur (Real.exp_pos _).le))).trans ?_
  rw [← one_add_mul]
  exact (mul_le_mul_of_nonneg_right hx (Real.exp_pos _).le).trans_eq
    (by rw [← Real.exp_add]; congr 1; ring)

/-- The actual passive layer on a subdivided time interval. Each
piece uses its own one-sided derivatives. The comparison field
has matching values, with no matching requirement on its time
derivative. The final unused piece records only the last trace. -/
theorem divided_layer_h6 (hα : 1 < α) (hu : α < 2) :
    ∃ C : ℝ, 0 < C ∧
    ∀ {S z b c β m : ℝ} {j N : ℕ} {F : ℕ → Field} {a τ ℓ : ℕ → ℝ}
      {f g : Field} {θ : Path} {u : Velocity} {G r : ℕ → Path}
      {d : ℝ → ℕ → ℝ} {L : ℝ → ℝ} {O : ℝ → Cut.Rotation} {U : ℝ → ℕ → Set Point}
      (h : Solves α f S θ u),
      let I := Finset.range (j+1)
      let q := fun i => shifted (τ i) (TorusFlow.passive (TorusFlow.of_solves h) g)
      let A := fun t k => TorusFlow.passive (TorusFlow.of_solves h) (F k) t
      let δ := fun i t => d (t + τ i) j
      SmoothPeriodic g → (∀ k ∈ I, SmoothPeriodic (F k)) →
      (∀ x, f x = ((∑ k ∈ I, F k x) + a j * g x) - z) →
      0 ≤ a j → C ≤ c → 40 ≤ b → prefactor α Cut.shape c ≤ b →
      0 ≤ β → β+5 ≤ m → S ≤ T b →
      τ 0 = 0 → (∀ i < N+1, τ (i+1) = ℓ i + τ i) →
      (∀ i < N+1, 0 < ℓ i ∧ 0 ≤ τ i ∧ ℓ i+τ i ≤ S) →
      (∀ i < N+1, FiniteTime.ClassicalPath (ℓ i) (G i) (time (ℓ i) (G i))) →
      (∀ i < N+1, G (i+1) 0 = G i (ℓ i)) →
      (∀ i < N+1, ContinuousOn (δ i) (Icc 0 (ℓ i))) →
      (∀ i < N+1, ∀ t ∈ Icc 0 (ℓ i), ∀ k ≤ j, 0 < d (t+τ i) k) →
      (∀ i < N+1, ∀ t ∈ Icc 0 (ℓ i), δ i t ≤ 1) →
      (∀ i < N+1, ∀ t ∈ Icc 0 (ℓ i), (δ i t)⁻¹ ≤ Real.exp (Q b j ^ m)) →
      (∀ i < N+1, ∀ t ∈ Icc 0 (ℓ i), FinReg 6 (r i t)) →
      (∀ i < N+1, IntegrableOn (fun t => size (δ i t) (r i t)) (Icc 0 (ℓ i))) →
      (∀ s ∈ Icc 0 S, 0 < L s) →
      (∀ s ∈ Icc 0 S, ∀ y, PV.radius (O s y) = PV.radius y) →
      (∀ s ∈ Icc 0 S, ∀ k < j, d s j ≤ d s k / 4) →
      (∀ s ∈ Icc 0 S, ∀ k ≤ j, factor α (a k) (d s k) ≤ 4 * H b k) →
      (∀ k < j, ∀ x, |F k x| ≤ a k) → (∀ x, |F j x| ≤ 2 * a j) →
      (∀ s ∈ Icc 0 S, ∀ k < j, EqOn (A s k) (fun _ => a k) (U s k)) →
      (∀ i < N+1, ∀ t ∈ Ioo 0 (ℓ i), ∀ k < j, ∀ x ∈ tsupport (q i t) ∪ tsupport (G i t),
        ∀ y ∉ U (t+τ i) k, d (t+τ i) k / 10 ≤ PV.radius (y-x)) →
      (∀ s ∈ Icc 0 S, IsOpen (U s j)) →
      (∀ i < N+1, ∀ t ∈ Ioo 0 (ℓ i), EqOn (q i t) (G i t) (U (t+τ i) j)) →
      (∀ s ∈ Icc 0 S, ∀ x ∉ U s j, ∀ y ∈ tsupport (A s j),
        d s j / 4 ≤ PV.radius (y-x)) →
      (∀ i < N+1, ∀ t ∈ Icc 0 (ℓ i), SupBound (δ i t) 7 (G i t) (Q b j ^ β)) →
      (∀ i < N+1, ∀ t ∈ Ioo 0 (ℓ i), ∀ x,
        let s := t+τ i
        time (ℓ i) (G i) t x + fderiv ℝ (G i t) x
          ((u s - a j • PV.Convolution.squareVelocity α (L s) (O s) (q i t) +
            a j • PV.Convolution.squareVelocity α (L s) (O s) (G i t)) x) = r i t x) →
      (∀ i < N+1, ∀ t ∈ Ioo 0 (ℓ i), ∃ v, HasDerivAt (δ i) v t ∧ |v / δ i t| ≤ c * H b j) →
      SupBound (δ 0 0) 6 (g - G 0 0) (Real.exp (-80 * Q b j ^ m)) →
      (∀ i < N+1, ∀ t ∈ Icc 0 (ℓ i),
        SupBound (δ i t) 6 (r i t) (Real.exp (-80 * Q b j ^ m))) →
      ∀ i < N+1, ∀ t ∈ Icc 0 (ℓ i),
        size (δ i t) (q i t - G i t) ≤ Real.exp (-20 * Q b j ^ m) ∧
        (∀ w : Word, w.length ≤ 4 → ∀ x, |jet (δ i t) w (q i t) x| < Q b j ^ (β+3) / 2) := by
  obtain ⟨C,hC,hseg⟩ := segment_inputs hα hu
  refine ⟨C,hC,?_⟩
  intro S z b c β m j N F a τ ℓ f g θ u G r d L O U h I q A δ hreg hF hdata ha hc hb hp
    hβ hm hdur hzero hnext htime hG hmatch hd hδ h₁ hcost hr hrc hL hO hsep hν ho hy
    hplat hdist hU he hys hbnd hres hg hinit hrsmall
  let P : ℕ → Piece := fun i =>
    { q := q i, G := G i, r := r i, d := δ i, S := ℓ i
      X := fun t => Synthesis.velocity α (∑ k ∈ I, A (t+τ i) k)
      χ := fun t => PV.Convolution.mask (L (t+τ i)) (O (t+τ i))
      H := c * H b j, B := Q b j ^ β, κ := Q b j ^ (β+4) }
  have hq₀ := TorusFlow.passive_regular (TorusFlow.of_solves h) h.velocitySmooth hreg
  have hq (i : ℕ) (hi : i < N+1) : Regular (ℓ i) (q i) :=
    shift_regular hq₀ (htime i hi).1 (htime i hi).2.1 (htime i hi).2.2
  have hδ' (i : ℕ) (hi : i < N+1) (t : ℝ) (ht : t ∈ Icc 0 (ℓ i)) : 0 < δ i t :=
    hδ i hi t ht j le_rfl
  have htotal : ∑ i ∈ Finset.range (N+1), ℓ i ≤ S := by
    calc
      _ = ∑ i ∈ Finset.range (N+1), (τ (i+1) - τ i) :=
        Finset.sum_congr rfl fun i hi => by
          rw [hnext i (Finset.mem_range.mp hi), add_sub_cancel_right]
      _ = ℓ N + τ N := by
        rw [Finset.sum_range_sub, hzero, sub_zero, hnext N (Nat.lt_succ_self _)]
      _ ≤ _ := (htime N (Nat.lt_succ_self _)).2.2
  have hM := large_budget hb (by linarith : 2 ≤ m) j
  have hs : S ≤ Q b j ^ m := (hdur.trans (time_le_Q hb j)).trans
    (Real.self_le_rpow_of_one_le (one_le_Q _ _) (by linarith))
  have hfin (i : ℕ) (hi : i < N+1) (t : ℝ) (ht : t ∈ Icc 0 (ℓ i)) : FinReg 6 (G i t) :=
    ((hG i hi).1 t ht).mono (by decide)
  have htrace (i : ℕ) (hi : i < N+1) : FinReg 6 (G (i+1) 0) := by
    rw [hmatch i hi]
    exact hfin i hi _ (right_mem_Icc.mpr (htime i hi).1.le)
  have ht (i : ℕ) (hi : i < N+1) :
      (P (i+1)).d 0 = (P i).d (P i).S ∧ (P (i+1)).q 0 = (P i).q (P i).S := by
    simp only [P, δ, q, shifted, zero_add, hnext i hi, and_self]
  have h₀ := Nat.succ_pos N
  have ht₀ := left_mem_Icc.mpr (htime 0 h₀).1.le
  have hin : FinReg 6 (q 0 0 - G 0 0) :=
    (FinReg.of_smooth ((hq 0 h₀).slice ht₀) 6).sub (hfin _ h₀ _ ht₀)
  have hqinit : q 0 0 = g := by simp [q,shifted,hzero,TorusFlow.passive_initial]
  have hinit' : SupBound (δ 0 0) 6 (q 0 0 - G 0 0) (Real.exp (-80 * Q b j ^ m)) := by
    rw [hqinit]
    exact hinit
  have hbudget := budget_from_glue (P := P) (N := N) hM
    (fun i hi => (htime i hi).1.le) (htotal.trans hs) hmatch hδ' hcost hin hinit' hrc hr hrsmall
  have hmem (i : ℕ) (hi : i < N+1) (t : ℝ) (hh : t ∈ Ioo 0 (ℓ i)) :
      t+τ i ∈ Icc 0 S :=
    shift_mem (htime i hi).2.1 (htime i hi).2.2 (Ioo_subset_Icc_self hh)
  have hloc (i : ℕ) (hi : i < N+1) (t : ℝ) (hh : t ∈ Ioo 0 (ℓ i)) :=
    let h' := hmem i hi t hh
    hseg (F := F) (a := a) (j := j) (g := g) (b := b) (c := c) (z := z)
      (T := ℓ i) (τ := τ i) (t := t) (d := d (t+τ i)) (G := G i t)
      (U := U (t+τ i)) (O := O (t+τ i)) (L := L (t+τ i)) h hreg hF hdata
      (htime i hi).1 (htime i hi).2.1 (htime i hi).2.2 (Ioo_subset_Icc_self hh)
      hb hc (hL _ h') (hO _ h') (hδ i hi t (Ioo_subset_Icc_self hh))
      (hsep _ h') (hν _ h') ho hy (hplat _ h') (hdist i hi t hh)
      (hU _ h') (he i hi t hh) (hys _ h')
  have hmodel (i : ℕ) (hi : i < N+1) (t : ℝ) (hh : t ∈ Ioo 0 (ℓ i)) (x : Point) :
      time (ℓ i) (G i) t x + fderiv ℝ (G i t) x
        (Cut.modelVelocity α (a j) ((P i).X t) ((P i).χ t) (q i t) (G i t) x) = r i t x := by
    have hh' := (hloc i hi t hh).2.2.2.2.2
    exact (congrArg (fun v : VectorField => time (ℓ i) (G i) t x +
      fderiv ℝ (G i t) x (v x)) hh').trans (hres i hi t hh x)
  have hall := (scaled_stability (P := P) (N := N) (D := Cut.shape) (j := j)
    hα hu ha (hC.le.trans hc) hb hp hβ hm (htotal.trans hdur) hq hG htrace ht hd hδ'
    (fun i hi t hh => h₁ i hi t (Ioo_subset_Icc_self hh)) hrc
    (fun i hi t hh => hr i hi t (Ioo_subset_Icc_self hh))
    (fun i hi t hh => (hloc i hi t hh).2.1)
    (fun i hi t hh => (hloc i hi t hh).2.2.1)
    (fun i hi t hh => (hloc i hi t hh).2.2.2.1)
    (fun i hi t hh => hbnd i hi t (Ioo_subset_Icc_self hh))
    (fun i hi t hh => (hloc i hi t hh).2.2.2.2.1) hmodel
    (fun i hi t hh => hν _ (hmem i hi t hh) j le_rfl) hg hbudget).2
  intro i hi t hh
  have hsize : size (δ i t) (q i t-G i t) ≤ Real.exp (-20 * Q b j ^ m) := hall i hi t hh
  have hsmall := hsize.trans (Real.exp_le_one_iff.mpr (by linarith only [hM]))
  exact ⟨hsize,fun _ hw x => strict_improvement (large_Q hb j) hβ (hδ' _ hi _ hh)
    (h₁ _ hi _ hh) ((hq _ hi).slice hh) ((hG _ hi).1 _ hh) (hbnd _ hi _ hh) hsmall hw x⟩

end GsqgSingular.GlobalEnergy

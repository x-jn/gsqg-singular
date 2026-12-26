/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.CausalObservedFamily
public import GsqgSingular.CausalObservedTail
public import GsqgSingular.OldFieldRows
public import GsqgSingular.BareTangentFamilies
public import GsqgSingular.BareTangentFlow

@[expose] public section

/-!
# Time and spatial regularity of the row velocity on a trial

The selected row subtracts the compact square convolution from the
entire velocity, leaving the old layers untouched. The proof uses
continuous dependence of every spatial jet of the convolution on
the moving cutoff and its orientation.
-/

noncomputable section
open Set
open scoped ContDiff
namespace GsqgSingular.BareTangent

open TorusFlow TrialYoung MovingFrame Scales FrameChain LayerScale
open PV.Convolution (squareVelocity square_regular exteriorVelocity_eq)
open Causal.Observed (speed speed_slices speed_periodic younger_velocity total)
open OldField (rowVelocity radius_transpose)

variable {α b first c C S : ℝ} {i n : ℕ}
  {W : ℕ → Schauder.Window}

theorem square_family {P : Type} [TopologicalSpace P] [CompactSpace P] [FirstCountableTopology P]
    {r : P → ℝ} {O : P → Point →L[ℝ] Point} {f : P → Field}
    (ha : 1 < α) (hu : α < 2) (hr : ∀ p, 0 < r p) (hrc : Continuous r)
    (hO : ∀ p z, PV.radius (O p z) = PV.radius z) (hOc : Continuous O)
    (hf : Family f) (hp : ∀ p, Periodic (f p)) :
    Family (fun p => squareVelocity α (r p) (O p) (f p)) := by
  have h := family_potential (δ := fun _ => 1) hu (fun _ => one_pos)
    continuous_const hr hrc hO hOc hf hp
  have he : (fun p => squareVelocity α (r p) (O p) (f p)) =
      fun p => Synthesis.rotatedGradient (potential α 1 (r p) (O p) (f p)) := by
    funext p x
    simpa only [Real.one_rpow,one_smul] using
      (potential_velocity 1 ha hu (hr p) (hO p) ⟨hf.slice p,hp p⟩ x).symm
  rw [he]
  exact ((family_d h (0,1)).post (g := fun a : ℝ => -a) contDiff_id.neg).prod
    (family_d h (1,0))

variable (ha : 1 < α) (hu : α < 2) (B : ℝ) (n : ℕ)
    (z : TrialUpdate.Trials W α b first c C) (y : ℕ → Stage b)

theorem young_smooth (i : ℕ) {t : ℝ} (ht : t ∈ Icc 0 (T b)) :
    SmoothPeriodic (younger ha hu.le B n z i t) := by
  rw [younger_eq_sum]
  exact regular_sum fun k _ => layer_regular ha hu.le B n z ⟨t,ht⟩ _

theorem young_family (i : ℕ) (hS : S ≤ T b) :
    Family (fun t : Icc 0 S => younger ha hu.le B n z i t) := by
  refine family_restrict (F := younger ha hu.le B n z i) ?_ (Icc_subset_Icc_right hS)
  simp only [younger_eq_sum]
  apply family_sum
  intro k _
  let j := i+k+1
  exact family_scale (ν := fun _ => Schauder.amplitude z j) continuous_const
    (family_of_continuous (FiniteHistory.history ha hu.le B (T_pos b) n j z).continuous)

theorem wind_eq (hi : i ≤ n) {t : ℝ} (ht : t ∈ Icc 0 (T b)) :
    rowVelocity ha hu B n z y i t = speed ha hu.le B (T_pos b) n z n t -
      squareVelocity α ((y i).F.δ (w b i) t * Causal.Observed.cutoff α b i)
        (transpose ((y i).F.e t)) (younger ha hu.le B n z i t) := by
  have hd := mul_pos ((y i).F.δ_pos (w_pos b i) ht) (Causal.Observed.cutoff_pos α b i)
  have ho := radius_transpose ((y i).F.unit t ht)
  unfold rowVelocity
  rw [show width b first (lengths y) (i+1) t = (y i).F.δ (w b i) t from rfl,
    exteriorVelocity_eq ha hu hd ho (young_smooth ha hu B n z i ht),
    younger_velocity ha hu.le B z hi ht,total ha hu.le B (T_pos b) n z ht]
  abel

theorem wind_family (hi : i ≤ n) (hS : S ≤ T b) :
    Family (fun t : Icc 0 S => rowVelocity ha hu B n z y i t) := by
  have hs : Icc 0 S ⊆ Icc 0 (T b) := Icc_subset_Icc_right hS
  let F := (y i).F
  let d := Causal.Observed.cutoff α b i
  have he : (fun t : Icc 0 S => rowVelocity ha hu B n z y i t) =
      fun t : Icc 0 S => speed ha hu.le B (T_pos b) n z n t -
        squareVelocity α (F.δ (w b i) t * d) (transpose (F.e t))
          (younger ha hu.le B n z i t) :=
    funext fun t => wind_eq ha hu B n z y hi (hs t.property)
  have hc : ContinuousOn (F.δ (w b i)) (Icc 0 S) :=
    (show ContinuousOn (F.δ (w b i)) (Icc 0 (T b)) from
      fun t ht => (F.dδ _ ht).continuousWithinAt).mono hs
  have hc' : ContinuousOn F.e (Icc 0 S) :=
    (show ContinuousOn F.e (Icc 0 (T b)) from
      fun t ht => (F.de t ht).continuousWithinAt).mono hs
  rw [he]
  have hq := square_family (r := fun t : Icc 0 S => F.δ (w b i) t * d)
    (O := fun t => transpose (F.e t))
    ha hu (fun t => mul_pos (F.δ_pos (w_pos b i) (hs t.property))
      (Causal.Observed.cutoff_pos α b i))
    (hc.domRestrict.mul continuous_const) (fun t => radius_transpose (F.unit t (hs t.property)))
    (transpose.continuous.comp hc'.domRestrict) (young_family ha hu B n z i hS)
    (fun t => (young_smooth ha hu B n z i (hs t.property)).2)
  exact ((speed_slices ha hu.le B (T_pos b) n z n hS).prod hq).post
    (g := fun p : Point × Point => p.1-p.2) (contDiff_fst.sub contDiff_snd)

theorem regular_of_family {U : Velocity} (h₀ : 0 < S)
    (h : Family (fun t : Icc 0 S => U t)) (hp : ∀ t ∈ Icc 0 S, Periodic (U t)) :
    Regular S U := by
  refine ⟨h₀,?_,fun t ht => (h.slice ⟨t,ht⟩).differentiable (by simp),?_,hp⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    exact h.continuous.comp
      ((continuous_subtypeVal.fst.subtype_mk (fun z => z.property.1)).prodMk continuous_subtypeVal.snd)
  · rw [continuousOn_iff_continuous_domRestrict]
    exact h.deriv.continuous.comp
      ((continuous_subtypeVal.fst.subtype_mk (fun z => z.property.1)).prodMk continuous_subtypeVal.snd)

theorem wind_regular (hi : i ≤ n) (h₀ : 0 < S) (hS : S ≤ T b) :
    Regular S (rowVelocity ha hu B n z y i) := by
  refine regular_of_family h₀ (wind_family ha hu B n z y hi hS) ?_
  · intro t ht
    have ht' := Icc_subset_Icc_right hS ht
    rw [wind_eq ha hu B n z y hi ht']
    have hp := speed_periodic ha hu.le B (T_pos b) n z n ht'
    have hq := (square_regular ha hu (mul_pos ((y i).F.δ_pos (w_pos b i) ht')
      (Causal.Observed.cutoff_pos α b i)) (radius_transpose ((y i).F.unit t ht'))
      (young_smooth ha hu B n z i ht')).2
    intro x k
    simp only [Pi.sub_apply,hp x k,hq x k]

end GsqgSingular.BareTangent

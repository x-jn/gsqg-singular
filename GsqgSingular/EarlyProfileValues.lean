/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.EarlyProfileMovingContinuity

@[expose] public section

/-!
# Dependence on the values of the prescribed fields

The regularizing kernel acts only on the unknown perturbation. For
the true singular kernel acting on the known profile, the uniform C¹
estimate already gives a common integrable majorant. In particular
the continuity hypothesis on that profile involves values alone.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped NNReal ContDiff Topology

namespace GsqgSingular.EarlyProfile

open MovingFrame (Mat Frame)
open TimeChange (longitudinal transverse speed)
open EarlyKernel (LocalKernel Kd kd_local kc εc)
open EarlyKernel.LocalKernel (part applyPV)
open GlobalEnergy (SupBound)

variable {X : Type*} [TopologicalSpace X] [FirstCountableTopology X]
  {α H R d M T A C : ℝ} {n m : ℕ}

theorem kernel_values {k : Field} {u : X → Field} (hk : LocalKernel k d C)
    (h : Continuous u.uncurry) (hr : ∀ p, ContDiff ℝ 1 (u p))
    (hA : 0 ≤ A) (hb : ∀ p, SupBound 1 (n+1) (u p) A) :
    Continuous (fun z : X × Point => applyPV k (u z.1) z.2) := by
  refine continuous_iff_continuousAt.mpr fun z => ?_
  let V := fun y : X × Point => part k (u y.1) y.2
  refine continuousAt_of_dominated (F := V)
    (Eventually.of_forall fun y => hk.part_measurable (hr y.1).continuous y.2)
    ?_ (hk.bound.integrable.mul_const (2*A)) ?_
  · refine Eventually.of_forall fun y => Eventually.of_forall ?_
    exact hk.part_bound (hr y.1) hA
      (fun x _ => by rw [Real.norm_eq_abs]; exact hb y.1 [] (Nat.zero_le _) x)
      (fun x _ => first_bound hA (hb y.1) x)
  filter_upwards with a
  have hs : Continuous (fun y : X × Point => u y.1 (y.2-a)) :=
    h.comp (continuous_fst.prodMk (continuous_snd.sub continuous_const))
  exact ((continuous_const (y := k a)).smul (hs.sub h)).continuousAt

theorem Kd_values {u : X → Field} (ha : 1 < α) (hb : α < 2) (hd : 0 < d)
    (h : Continuous u.uncurry) (hr : ∀ p, ContDiff ℝ 1 (u p))
    (hA : 0 ≤ A) (hu : ∀ p, SupBound 1 (n+1) (u p) A) :
    Continuous (fun z : X × Point => Kd α d (u z.1) z.2) :=
  (kernel_values (kd_local ha hb hd false) h hr hA hu).prodMk
    (kernel_values (kd_local ha hb hd true) h hr hA hu)

variable {N : X → ℝ → Mat} {F : ∀ x, Frame T (N x)}
  {S : X → ℝ} {O Y : X → Velocity} {Wb W : X → Path} {g : X → Field}
  {K J G L : ℝ≥0}

/-- Local uniform dependence on every prescribed function is only
required for values. All observations are on the rescaled intervals,
so there is no need to choose a common extension in time. -/
theorem moving_values (ha : 1 < α) (hb : α < 2) (hd : 0 < d)
    (hN : Continuous (fun z : X × Icc 0 T => N z.1 z.2))
    (hT : 0 ≤ T) (hc : Continuous S)
    (hS : ∀ x, S x ∈ Icc 0 T)
    (ho : Continuous (fun z : (X × Icc (0:ℝ) 1) × Point =>
      O z.1.1 (S z.1.1 * z.1.2) z.2))
    (hy : Continuous (fun z : (X × Icc (0:ℝ) 1) × Point =>
      Y z.1.1 (S z.1.1 * z.1.2) z.2))
    (hw : Continuous (fun z : (X × Icc (0:ℝ) 1) × Point =>
      Wb z.1.1 (S z.1.1 * z.1.2) z.2))
    (hw' : ∀ p, Spatial (S p) (n+1) (Wb p))
    (hA : 0 ≤ A) (hwA : ∀ p, ∀ s ∈ Icc 0 (S p), SupBound 1 (n+1) (Wb p s) A)
    (hg : Continuous (fun z : X × Point => g z.1 z.2))
    (h : ∀ x, Bounds (S x) K L J G (cutoff R) (kc α d (εc α M))
      (earlyInput α d (longitudinal (F x)) (transverse (F x)) (speed α H T (F x).g)
        (Wb x) (O x) (Y x) (g x)))
    (had : ∀ x, Admissible (S x) (W x))
    (hs : ∀ x, Spatial (S x) (m+1) (W x))
    (ht : ∀ x, Transport (S x)
      (movingDrift α d M R H (F x) (Wb x) (O x) (Y x) (W x)) (W x))
    (hterm : ∀ x, W x (S x) = g x) :
    Continuous (fun z : (X × Icc (0:ℝ) 1) × Point =>
      W z.1.1 (S z.1.1 * z.1.2) z.2) := by
  have hd' := ClockContinuity.fields (F := F) (α := α) (H := H) (f := 1) hT hN
  have ht' (z : X × Icc (0:ℝ) 1) : S z.1 * z.2 ∈ Icc 0 (S z.1) :=
    unit_time (hS z.1).1 z.2.property
  have hsub (z : X × Icc (0:ℝ) 1) : S z.1 * z.2 ∈ Icc 0 T :=
    Icc_subset_Icc_right (hS z.1).2 (ht' z)
  let a (z : X × Icc (0:ℝ) 1) : X × Icc (0:ℝ) T := (z.1,⟨_,hsub z⟩)
  have ha' : Continuous a := continuous_fst.prodMk
    (((hc.comp continuous_fst).mul continuous_snd.subtypeVal).subtype_mk hsub)
  have hu : ∀ x, S x ≤ (T.toNNReal : ℝ) := fun x => (hS x).2.trans (Real.le_coe_toNNReal _)
  have hK := Kd_values (u := fun z : X × Icc (0:ℝ) 1 => Wb z.1 (S z.1 * z.2))
    ha hb hd hw (fun z => ((hw' z.1).1 _ (ht' z)).of_le (by simp))
    hA (fun z => hwA z.1 _ (ht' z))
  let ν (x : X) := speed α H T (F x).g
  have hν : Continuous (fun z : X × Icc (0:ℝ) 1 => ν z.1 (S z.1 * z.2)) :=
    hd'.speed.comp ha'
  have hB : Continuous (fun z : (X × Icc (0:ℝ) 1) × Point =>
      (background α d (ν z.1.1) (Wb z.1.1) (O z.1.1) + Y z.1.1)
        (S z.1.1 * z.1.2) z.2) :=
    (((hν.comp continuous_fst).smul hK).add ho).add hy
  have hp := prepared_family (χ := fun x => longitudinal (F x))
    (b := fun x => transverse (F x)) (ν := ν) (Wb := Wb) (g := g)
    (B := fun p => background α d (ν p) (Wb p) (O p) + Y p) hc
    (hd'.frame.chi.comp ha') (hd'.frame.shear.comp ha') hν hB hw hg
  exact Family.solutions_normalized h hu hp had hs ht hterm

end GsqgSingular.EarlyProfile

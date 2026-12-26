/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.EarlyProfileMoving
public import GsqgSingular.ClockContinuity

@[expose] public section

/-!
# Continuous assignment on the physical early intervals

The terminal times are the joining times of the strip clock. Their
continuity and the drift coefficients are read from the same physical
frame. The exterior fields are compared on compact sets of the plane.
-/

noncomputable section
open Set
open scoped NNReal ContDiff

namespace GsqgSingular.EarlyProfile
open MovingFrame (Mat Frame)
open TimeChange (longitudinal transverse speed)
open EarlyKernel (kc εc)

variable {X : Type*} [TopologicalSpace X] [FirstCountableTopology X]
  {α H f Q R d M T : ℝ} {N : X → ℝ → Mat} {F : ∀ x, Frame T (N x)}
  {S : X → ℝ} {b : X → ℝ → ℝ} {O Y : X → Velocity} {Wb W : X → Path} {g : X → Field}
  {m : ℕ} {K J G L : ℝ≥0}

theorem moving_assignment (ha : 1 < α) (hb : α < 2) (hd : 0 < d)
    (hc : ClockContinuity.Coefficients α H f Q F b S)
    (hS : ∀ x, S x ∈ Icc 0 T)
    (ho : Continuous (fun z : (X × Icc (0:ℝ) T) × Point => O z.1.1 z.1.2 z.2))
    (hy : Continuous (fun z : (X × Icc (0:ℝ) T) × Point => Y z.1.1 z.1.2 z.2))
    (hw : CJets 1 (fun z : X × Icc (0:ℝ) T => Wb z.1 z.2))
    (hg : Continuous (fun z : X × Point => g z.1 z.2))
    (h : ∀ x, Bounds (S x) K L J G (cutoff R) (kc α d (εc α M))
      (earlyInput α d (longitudinal (F x)) (transverse (F x)) (speed α H T (F x).g)
        (Wb x) (O x) (Y x) (g x)))
    (had : ∀ x, Admissible (S x) (W x))
    (hs : ∀ x, Spatial (S x) (m+1) (W x))
    (ht : ∀ x, Transport (S x)
      (movingDrift α d M R H (F x) (Wb x) (O x) (Y x) (W x)) (W x))
    (hterm : ∀ x, W x (S x) = g x) : LocallyUniform S W := by
  have hsub (z : X × Icc (0:ℝ) 1) : S z.1 * z.2 ∈ Icc 0 T :=
    Icc_subset_Icc_right (hS z.1).2 (unit_time (hS z.1).1 z.2.property)
  let a (z : X × Icc (0:ℝ) 1) : X × Icc (0:ℝ) T := (z.1,⟨_,hsub z⟩)
  have ht' : Continuous a := continuous_fst.prodMk
    (((hc.change.start.comp continuous_fst).mul continuous_snd.subtypeVal).subtype_mk hsub)
  have hu : ∀ x, S x ≤ (T.toNNReal : ℝ) := fun x => (hS x).2.trans (Real.le_coe_toNNReal _)
  exact early_assignment (χ := fun x => longitudinal (F x))
    (b := fun x => transverse (F x)) (ν := fun x => speed α H T (F x).g)
    (O := O) (Y := Y) (Wb := Wb) ha hb hd hc.change.start hu
    (hc.physical.frame.chi.comp ht') (hc.physical.frame.shear.comp ht')
    (hc.physical.speed.comp ht')
    (ho.comp ((ht'.comp continuous_fst).prodMk continuous_snd))
    (hy.comp ((ht'.comp continuous_fst).prodMk continuous_snd))
    (hw.reindex ht') hg h had hs ht hterm

end GsqgSingular.EarlyProfile

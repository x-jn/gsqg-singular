/- Jianuo Xu. CC BY 4.0.
   Early regularized transport, paper/early.tex, equations ep:transport and ep:diff. -/
module

public import GsqgSingular.Spec

@[expose] public section

noncomputable section
open Set MeasureTheory
open scoped ContDiff

namespace GsqgSingular.EarlyProfile

/-- The plane convolution in the early equation. Its integrability is checked
for compactly supported kernels and bounded continuous inputs. -/
def conv (k : Point → Point) (f : Field) (x : Point) : Point :=
  ∫ y, f (x - y) • k y

/-- V includes the affine horizontal drift and background field. -/
def velocity (V : Velocity) (ν ξ : ℝ → ℝ) (k : Point → Point) (Wb W : Path) :
    Velocity := fun t x => V t x + (ν t * ξ x.1) • conv k (W t - Wb t) x

/-- The perturbation velocity in ep:diff, with Y the separated young field. -/
def forcing (Y : Velocity) (ν ξ : ℝ → ℝ) (k : Point → Point) (u : Path) :
    Velocity := fun t x => Y t x + (ν t * ξ x.1) • conv k (u t) x

def Transport (T : ℝ) (v : Velocity) (W : Path) : Prop :=
  ∀ t ∈ Icc 0 T, ∀ x, HasDerivWithinAt (fun s => W s x)
    (-(fderiv ℝ (W t) x (v t x))) (Icc 0 T) t

def source (v F : Velocity) (Wb u : Path) : Path := fun t x =>
  -(fderiv ℝ (u t) x (v t x)) - fderiv ℝ (Wb t) x (F t x)

def Difference (T : ℝ) (v F : Velocity) (Wb u : Path) : Prop :=
  ∀ t ∈ Icc 0 T, ∀ x, HasDerivWithinAt (fun s => u s x)
    (source v F Wb u t x) (Icc 0 T) t

/-- Spatial regularity on a closed time interval with joint continuity. -/
def Spatial {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : ℝ) (m : ℕ) (f : ℝ → Point → E) : Prop :=
  (∀ t ∈ Icc 0 T, ContDiff ℝ m (f t)) ∧
  ∀ j ≤ m, ContinuousOn (fun p : ℝ × Point => iteratedFDeriv ℝ j (f p.1) p.2)
    (Icc 0 T ×ˢ (univ : Set Point))

/-- A single compact support before the sharper early energy estimates. -/
def CompactSlab (T : ℝ) (u : Path) : Prop :=
  ∃ K, IsCompact K ∧ ∀ t ∈ Icc 0 T, Function.support (u t) ⊆ K

end GsqgSingular.EarlyProfile


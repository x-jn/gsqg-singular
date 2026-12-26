/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.LateAnalyticMotionBound
public import GsqgSingular.LateAnalyticPacket
public import GsqgSingular.LateGraphParametric

@[expose] public section

/-!
# The moving nonlinear potential along a parametric physical evolution
-/

noncomputable section
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 850000
open Set
open scoped ENNReal

namespace GsqgSingular.LateAnalytic
open Horizontal Horizontal.VerticalJet Horizontal.Capped LateGraph LateIteration
open LateGraph.Moving.Stretch

variable {L E α ε a R C H l : ℝ} {m : ℕ} {φ χ : ℝ → ℝ}
    {Z : Type*} [TopologicalSpace Z] {D : Z → Motion L E}

theorem motion_local (h : Motion.Parametric D a) (α : ℝ) (b c : ℕ) :
    LocallyBounded (P := fun z => (D z).clock α b c) (fun z => (D z).stretch α b c) :=
  locallyBounded_of_continuous
    (continuous_const.add (h.freq_continuous.inv₀ (fun z => (D z).freq.ne')))

theorem motion_shear (h : Motion.Parametric D a) (α : ℝ) (b c : ℕ) :
    RealTracked (P' := fun z => (D z).clock α b c) (Icc a 0)
      (fun z => (D z).shearPath) :=
  Motion.track_clock (P := fun z => (D z).clock α b c)
    (fun z => (D z).B) (fun z => (D z).shearPath) (fun _ _ => rfl) h.shear

variable (w : Propagator.StripProfile α ε φ) (hm : 0 < m)
    (hp : GraphKernel.ProfileJet ε m (Propagator.signedProfile φ) R)
    (hχ : GraphKernel.Window χ) (d : ℝ) (b c : ℕ)
    {Bhat : ∀ z, C(((D z).clock α b c).Time,ℝ)}
    {E₀ E₁ : ∀ z, Packet ((D z).clock α b c) ε C H l m →
      Packet ((D z).clock α b c) ε C H l m}
    {f v : ∀ z, Packet ((D z).clock α b c) ε C H l m}

theorem motion_tracked (h : Motion.Parametric D a)
    (h₀ : PreparedOld.Late.ContinuousFamily (Icc a 0) (fun z => (D z).clock α b c) ε C H l m E₀)
    (h₁ : YoungStrip.Late.Preserves (fun z => (D z).clock α b c) ε C H l m E₁)
    (hb : RealTracked (P' := fun z => (D z).clock α b c) (Icc a 0) Bhat)
    (hf : Tracked (Icc a 0) f) (hv : Tracked (Icc a 0) v)
    (hodd : ∀ z, Parity (-1) (f z + v z))
    (hf' : ∀ z, Safe ((D z).stretch α b c) (f z))
    (hv' : ∀ z, Safe ((D z).stretch α b c) (f z + v z)) :
    Tracked (Icc a 0) (fun z => nonlinear w (motion_bound (D z) α b c)
      ((D z).stretch α b c) (finiteKernel (data w hm hp) hχ d)
      (D z).shearPath (Bhat z) (E₀ z) (E₁ z) (f z) (v z)) :=
  response_tracked w hm hp hχ d (fun z => motion_bound (D z) α b c)
    (fun z => (D z).stretch α b c) (fun z => (D z).shearPath) Bhat h₀ h₁
    (h.scale_continuous α b c) (motion_local h α b c) (motion_shear h α b c)
    hb hf hv hodd hf' hv'

end GsqgSingular.LateAnalytic

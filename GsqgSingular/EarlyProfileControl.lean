/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.EarlyProfileLift
public import GsqgSingular.EarlyProfileCoordinates
public import GsqgSingular.EarlyEnergyPhysical

@[expose] public section

/-!
# Uniform regularity for the actual early velocity

Use the energy bound on the correction and the prescribed slow profile.
After one derivative for interpolation and one derivative for the
singular integral the resulting continuity holds at every spatial point.
In particular it applies without a flatness assumption at that point.
-/

noncomputable section
open Set

namespace GsqgSingular.EarlyProfile
open EarlyEnergy (Cb Stream Tuning)
open EarlyKernel (Kd)

variable {a : Tuning} {l H r : ℝ} {i : ℕ} {W : Path} {s : Stream}

theorem controlled_cb (hb : s.Slow a l H) (hc : s.Control a l W H)
    (hi : i+2 ≤ a.m) (hr : r ∈ Icc 0 H) : Cb i (W r) (1+a.D) := by
  have h : Cb (a.m+1) (s.Wb r) a.D :=
    ⟨(hb.slow.1 r hr).of_le (by simp),zero_le_one.trans a.slow,hb.slowBound r hr⟩
  have hu := (hc.uniform r hr i hi).plus (h.restrict (by omega))
  simpa only [Pi.sub_apply,sub_add_cancel] using hu

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [FirstCountableTopology Y]
  {S : X → ℝ} {u : X → Path} {s₀ : X → Stream} {g : X → Field} {p : Y → X} {t : Y → ℝ}

theorem LocallyUniform.controlled_jets (hu : LocallyUniform S u)
    (hS : ∀ x, 0 ≤ S x) (hSc : Continuous S)
    (hb : ∀ x, (s₀ x).Slow a l (S x))
    (hs : ∀ x, (s₀ x).Solution a l (S x) (g x) (u x))
    (hc : ∀ x, (s₀ x).Control a l (u x) (S x))
    (hi : i+4 ≤ a.m) (hp : Continuous p) (ht : Continuous t)
    (h : ∀ y, t y ∈ Icc 0 (S (p y))) :
    CJets (i+1) (fun y => u (p y) (t y)) ∧
      CJets i (fun y => Kd a.α (a.d l) (u (p y) (t y))) := by
  have hA : 0 ≤ 1+a.D := add_nonneg zero_le_one (zero_le_one.trans a.slow)
  have he := hu.physical_jets (m := i+1) hS hSc hA
    (fun x => (hs x).profile.of_le (by omega))
    (fun x _ hr => (controlled_cb (hb x) (hc x) (by omega) hr).bound)
    hp ht h
  exact ⟨he,EarlyKernel.Kd_jets a.lower a.upper (PacketBudget.radius_pos _ _ _) he⟩

theorem LocallyUniform.controlled_jacobian (hu : LocallyUniform S u)
    (hS : ∀ x, 0 ≤ S x) (hSc : Continuous S)
    (hb : ∀ x, (s₀ x).Slow a l (S x))
    (hs : ∀ x, (s₀ x).Solution a l (S x) (g x) (u x))
    (hc : ∀ x, (s₀ x).Control a l (u x) (S x))
    (hp : Continuous p) (ht : Continuous t) (h : ∀ y, t y ∈ Icc 0 (S (p y))) :
    Continuous (fun z : Y × Point =>
      fderiv ℝ (Kd a.α (a.d l) (u (p z.1) (t z.1))) z.2) := by
  have hm := a.order
  exact (hu.controlled_jets (i := 1) hS hSc hb hs hc (by omega) hp ht h).2.deriv.continuous

end GsqgSingular.EarlyProfile

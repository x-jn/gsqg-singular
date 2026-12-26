/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.OldFlowSupports
public import GsqgSingular.FlowClock

@[expose] public section

/-!
# Transported support on the torus

This uses the actual inverse flow defining the passive scalar. The proof
moves from the closed support to the closed support of its initial data,
chooses a short lift there and transports that lift forward. All conditions
on the clock factor and on the remainder are restricted to the given prefix.
-/

noncomputable section
namespace GsqgSingular.OldFlow
open Set Real Filter MovingFrame TorusFlow SmoothStability

variable {T S a b l B α w E : ℝ} {M : ℝ → Mat}
    {F : Frame T M} {k : ℝ → ℝ} {U : Velocity} {x y : Point}
    (hα : 1 < α) (hu : α ≤ 2) (hS : 0 < S) (f g : Smooth)

theorem clock_continuous (B : ℝ) (u v : Icc 0 S) :
    Continuous (Clock.clockFlow hα hu B hS f u v) := by
  let d := Clock.displacementHistory hα hu B hS f (u,v)
  have hv : Continuous (TorusFlow.vector d) :=
    d.1.regular.1.continuous.prodMk d.2.regular.1.continuous
  exact (continuous_id.add hv).congr fun z =>
    Clock.displacementHistory_eq hα hu B hS f u v z

theorem passive_back (B : ℝ) (t : Icc 0 S)
    (hy : y ∈ tsupport (Clock.clockPassive hα hu B hS f g t)) :
    Clock.clockFlow hα hu B hS f t ⟨0,left_mem_Icc.mpr hS.le⟩ y ∈ tsupport g.val := by
  rw [Clock.clockPassive_pullback hα hu B hS f g t] at hy
  let t₀ : Icc 0 S := ⟨0,left_mem_Icc.mpr hS.le⟩
  let W := Clock.clockFlow hα hu B hS f t t₀
  have hs : Function.support (g.val ∘ W) ⊆ W ⁻¹' tsupport g.val :=
    fun _ hz => subset_closure (s := Function.support g.val) hz
  exact closure_minimal hs ((isClosed_tsupport g.val).preimage
    (clock_continuous hα hu hS f B t t₀)) hy

theorem Supports.clock (h : Supports F w l a b U k (allowance l))
    (hb : b ≤ S) (hB : ∀ r ∈ Icc 0 b, Clock.h4 (Clock.transported hα hu B f r) ≤ B)
    (hc : 0 ≤ E) (hf : ∀ r ∈ Icc 0 b, ∀ z,
      PV.radius (Clock.physicalVelocity hα hu B f r z-U r z) ≤ k r*E)
    (he : b*E ≤ allowance l/2) (t : Icc 0 S) (ht : t.val ≤ b)
    (hx : PV.radius x / k 0 ≤ allowance l/2) :
    Inside F w l a t (Clock.clockFlow hα hu B hS f ⟨0,left_mem_Icc.mpr hS.le⟩ t x) := by
  apply h.actual (lift_regular hS (Clock.advectionHistory hα hu B S f)) t ht hc _ he hx
  intro r hr z
  rw [Clock.lifted_eq hα hu B hS f (Icc_subset_Icc_right hb hr) z,Clock.factor_eq_one (hB _ hr),
    inv_one,one_smul]
  exact hf r hr z

theorem Supports.passive (h : Supports F w l a b U k (allowance l))
    (hb : b ≤ S) (hB : ∀ r ∈ Icc 0 b, Clock.h4 (Clock.transported hα hu B f r) ≤ B)
    (hc : 0 ≤ E) (hf : ∀ r ∈ Icc 0 b, ∀ z,
      PV.radius (Clock.physicalVelocity hα hu B f r z-U r z) ≤ k r*E)
    (he : b*E ≤ allowance l/2)
    (hx : ∀ x ∈ tsupport g.val, ∃ n : Mode, PV.radius (x+lattice n) / k 0 ≤ allowance l/2)
    (t : Icc 0 S) (ht : t.val ≤ b) (hy : y ∈ tsupport (Clock.clockPassive hα hu B hS f g t)) :
    ∃ n : Mode, Inside F w l a t (y+lattice n) := by
  let t₀ : Icc 0 S := ⟨0,left_mem_Icc.mpr hS.le⟩
  let z := Clock.clockFlow hα hu B hS f t t₀ y
  have hz : z ∈ tsupport g.val := passive_back hα hu hS f g B t hy
  obtain ⟨n,hn⟩ := hx z hz
  have hforward : Clock.clockFlow hα hu B hS f t₀ t z = y :=
    (Clock.clockFlow hα hu B hS f t₀ t).apply_symm_apply y
  have hi := Supports.clock hα hu hS f h hb hB hc hf he t ht hn
  rw [Clock.clockFlow_lattice,hforward] at hi
  exact ⟨n,hi⟩

end GsqgSingular.OldFlow
end

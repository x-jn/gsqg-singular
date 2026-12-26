/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.FirstProfileFreeFamily

@[expose] public section

/-!
# Large finite-time stretching on a smooth unforced torus

The witness is the selected strip with no younger layers. It may
depend on both the prescribed stretching and the scalar size.
No singularity of an individual datum follows from this statement.
-/

noncomputable section
namespace GsqgSingular.FirstProfile

open Set Filter TorusFlow Scales
open scoped Real Topology

variable {α : ℝ}

set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1800000

theorem free_stretch (ha : 1 < α) (hu : α < 2) {ε : ℝ} (hε : 0 < ε) (A : ℝ) :
    ∃ (q : Field) (θ : Path) (u : Velocity) (h : Solves α q 1 θ u),
      Datum q ∧ Function.Even q ∧
      (∀ t ∈ Icc (0:ℝ) 1, θ t (0,π) < θ t 0 ∧
        (∀ x, |θ t x| + ‖fderiv ℝ (θ t) x‖ < ε) ∧
        FiniteEnergy θ u t ∧ mean (θ t) = 0 ∧
        mean (fun x => θ t x ^ 2) = mean (fun x => q x ^ 2) ∧
        hamiltonian α (θ t) = hamiltonian α q) ∧
      (∃ δ : ℝ, FlatStrip δ θ) ∧
      (∀ r t : Icc (0:ℝ) 1, TorusFlow.flow (of_solves h) r t 0 = 0) ∧
      A < horizontalLength h ⟨1,right_mem_Icc.mpr zero_le_one⟩ := by
  obtain ⟨c,C,H,F,K,hc,_,_,_,_,hG⟩ := free_family ha hu
  have hL : Tendsto (fun b => L b 0) atTop atTop := by
    simpa only [L_zero] using Real.tendsto_exp_atTop
  have hg : Tendsto (fun b => Real.exp (c*L b 0)) atTop atTop :=
    Real.tendsto_exp_atTop.comp (hL.const_mul_atTop hc)
  have hs : Tendsto (fun b => H / L b 0) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hL
  obtain ⟨b,hb,ha',hs'⟩ := (hG.and
    ((hg.eventually (eventually_gt_atTop A)).and (hs.eventually (gt_mem_nhds hε)))).exists
  obtain ⟨q,θ,u,h,hq,he,htime,⟨δ,hδ,_⟩,hfix,_,hstretch⟩ := hb
  refine ⟨q,θ,u,h,hq,he,?_,⟨δ,hδ⟩,hfix,ha'.trans_le hstretch.1⟩
  intro t ht
  obtain ⟨h₁,h₂,h₃⟩ := htime t ht
  exact ⟨h₁,fun x => (h₂ x).trans_lt hs',h₃⟩

end GsqgSingular.FirstProfile

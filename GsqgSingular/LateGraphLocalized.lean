/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.LateGraphMask
public import GsqgSingular.LateProfileSupport
public import GsqgSingular.Horizontal.LatticeReal
public import GsqgSingular.Horizontal.LatticeInverse
public import GsqgSingular.GraphLevelLatticePhysical

@[expose] public section

/-!
# Transferring physical support to the entire coefficient path

On a Hermitian lattice, equality on the bands determines the full jet.
This turns the support of a real residual into exact invariance under
the next window, including the zero frequency.
-/

noncomputable section
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 700000
open Set
open scoped ENNReal
namespace GsqgSingular.LateGraph
open Horizontal VerticalJet Capped
open LateProfile.Primitive (Localized edge)

variable {T : Type*} [TopologicalSpace T] [CompactSpace T]
  {G : Grid} {W : Weights T} {ε K ρ Δ B c : ℝ} {m i : ℕ}
  {U : Space G (ENNReal.ofReal K) W (domain ε) m}

theorem synth_zero_of_field (he : 0 < ε) (hu : ε ≤ 1/10)
    (hU : Hermitian U) (t : T) (x : ℝ)
    (hs : ∀ y ∈ GraphLevel.bands ε, field U t (x,y) = 0) :
    synth G (ENNReal.ofReal K) W (domain ε) m x t U = 0 := by
  obtain ⟨hl,hd⟩ := domain_geometry he hu
  apply coord_zero_injective _ m hl hd
  rw [map_zero]
  refine ContinuousMap.ext fun y => ?_
  have hy : y.val ∈ GraphLevel.bands ε := by rw [bands_eq_domain]; exact y.property
  have h : value 0 (synth G (ENNReal.ofReal K) W (domain ε) m x t U) y =
      (field U t (x,y.val):ℂ) := hU.represents t (x,y.val) y.property
  rw [hs _ hy,Complex.ofReal_zero,GraphLevel.Lattice.value_at] at h
  exact h

theorem Admissible.mask_of_localized (h : Admissible W K ρ)
    (he : 0 < ε) (hu : ε ≤ 1/10) (hΔ : 0 < Δ)
    (hb : CutBound G Δ (i+1) m K ρ B c)
    (hU : Hermitian U)
    (hs : ∀ t, Localized (G.period/2) (edge Δ i) (field U t) ε) :
    h.mask G (domain ε) m (etaCoeff G Δ (i+1)) U = U := by
  refine ext_synth fun x t => ?_
  rw [h.eta_mask hb]
  let f := fun x => synth G (ENNReal.ofReal K) W (domain ε) m x t U
  have hp : Function.Periodic f G.period := Capped.periodic U t
  obtain ⟨k,hk,_⟩ := existsUnique_sub_zsmul_mem_Ico G.period_pos x (-(G.period/2))
  let z := x-k • G.period
  have hz : |z| ≤ G.period/2 := abs_le.mpr ⟨hk.1,by unfold z; linarith only [hk.2]⟩
  change (eta G Δ (i+1) x:ℂ) • f x = f x
  rw [← hp.sub_zsmul_eq k,← (eta_periodic G Δ (i+1)).sub_zsmul_eq (x := x) k]
  rcases le_or_gt |z| (edge Δ i) with h₁|h₁
  · rw [eta_next_one (i := i) hΔ hz h₁,Complex.ofReal_one,one_smul]
  have hf : f z = 0 := synth_zero_of_field he hu hU t z (hs t z h₁ hz)
  change (eta G Δ (i+1) z:ℂ) • f z = f z
  rw [hf,smul_zero]

end GsqgSingular.LateGraph

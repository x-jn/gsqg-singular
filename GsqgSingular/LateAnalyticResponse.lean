/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.LateAnalyticN
public import GsqgSingular.LateAnalyticShear
public import GsqgSingular.LateAnalyticTracked
public import GsqgSingular.LateGraphOperator

@[expose] public section

/-!
# Real-even symmetry and parameter continuity of the late packet response
-/

noncomputable section
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 850000
open Set
open scoped ENNReal

open scoped ComplexConjugate
namespace GsqgSingular.LateAnalytic
open Horizontal Horizontal.VerticalJet Horizontal.Capped LateIteration LateGraph
open LateGraph.Moving.Stretch LateLipschitz

variable {G : Grid} {K α ε R d L r : ℝ} {m : ℕ} {φ χ : ℝ → ℝ}
    (w : Propagator.StripProfile α ε φ) {D : KernelData ε m}

theorem symmetric_cut (hm : 0 < m) (hp : GraphKernel.ProfileJet ε m
    (Propagator.signedProfile φ) R) (hχ : GraphKernel.Window χ) (d : ℝ) :
    Symmetric (finiteKernel (data w hm hp) hχ d) := by
  refine ⟨⟨GraphLevel.signedDensity φ,GraphLevel.signedDensity_odd φ,rfl⟩,?_⟩
  intro t
  change χ (-t/d) = χ (t/d)
  rw [neg_div,hχ.even _]

section Single
variable {P : Moving} (hr : P.r₀ ≤ 1) (S : Moving.Stretch P) (B Bhat : C(P.Time,ℝ))
    {E₀ E₁ : P.Paths G K (domain ε) m → P.Paths G K (domain ε) m}
    {f v : P.Paths G K (domain ε) m}

theorem nonlinear_parity (hD : Symmetric D)
    (hf : Parity (-1) f) (hv : Parity (-1) v)
    (hs : 8 * ‖S.toPlain f‖ < 1) (hs' : 8 * ‖S.toPlain (f+v)‖ < 1)
    (he : Parity 1 (E₀ f)) (he' : Parity 1 (E₀ (f+v))) (he₁ : Parity 1 (E₁ (f+v))) :
    Parity 1 (nonlinear w hr S D B Bhat E₀ E₁ f v) := by
  have h₁ := parity_shear w (B-Bhat) hv
  have h₂ := parity_bilinear w hr Bhat hf hv
  have h₃ := parity_scalar (parity_bilinear w hr Bhat hv hv)
    (a := (1/2:ℂ)) (by simp [map_ofNat])
  have h₄ := (S.Q_parity hD hs' (hf.add hv)).sub (S.Q_parity hD hs hf)
  exact ((((h₁.add h₂).add h₃).add h₄).add (he'.sub he)).add he₁

end Single


section Family
variable {Z : Type*} [TopologicalSpace Z]
    {I : Set ℝ} [CompactSpace I] {P : Z → Moving} (hr : ∀ z, (P z).r₀ ≤ 1)
    {S : ∀ z, Moving.Stretch (P z)} {B Bhat : ∀ z, C((P z).Time,ℝ)}
    {E₀ E₁ : ∀ z, (P z).Paths G K (domain ε) m → (P z).Paths G K (domain ε) m}
    {f v : ∀ z, (P z).Paths G K (domain ε) m}

theorem nonlinear_tracked_local (D : KernelData ε m)
    (hS : ScaleTracked I S) (hL : LocallyBounded S)
    (hB : RealTracked I B) (hBhat : RealTracked I Bhat)
    (hf : Tracked I f) (hv : Tracked I v)
    (hr' : 0 ≤ r) (hs : 8*r < 1)
    (hf' : ∀ z, ‖(S z).toPlain (f z)‖ ≤ r)
    (hv' : ∀ z, ‖(S z).toPlain (f z + v z)‖ ≤ r)
    (he : Tracked I (fun z => E₀ z (f z)))
    (he' : Tracked I (fun z => E₀ z (f z + v z)))
    (he₁ : Tracked I (fun z => E₁ z (f z + v z))) :
    Tracked I (fun z => nonlinear w (hr z) (S z) D (B z) (Bhat z)
      (E₀ z) (E₁ z) (f z) (v z)) := by
  have h₁ := tracked_shear w (realTracked_sub hB hBhat) hv
  have h₂ := tracked_bilinear w hr hBhat hf hv
  have h₃ := tracked_smul (tracked_bilinear w hr hBhat hv hv) (1/2:ℂ)
  have h₄ := (Q_tracked_local D hS hL (hf.add hv) hr' hs hv').sub
    (Q_tracked_local D hS hL hf hr' hs hf')
  exact ((((h₁.add h₂).add h₃).add h₄).add (he'.sub he)).add he₁

theorem nonlinear_tracked (D : KernelData ε m)
    (hS : ScaleTracked I S) (hL : ∀ z, (S z).maxScale ≤ L)
    (hB : RealTracked I B) (hBhat : RealTracked I Bhat)
    (hf : Tracked I f) (hv : Tracked I v)
    (hr' : 0 ≤ r) (hs : 8*r < 1)
    (hf' : ∀ z, ‖(S z).toPlain (f z)‖ ≤ r)
    (hv' : ∀ z, ‖(S z).toPlain (f z + v z)‖ ≤ r)
    (he : Tracked I (fun z => E₀ z (f z)))
    (he' : Tracked I (fun z => E₀ z (f z + v z)))
    (he₁ : Tracked I (fun z => E₁ z (f z + v z))) :
    Tracked I (fun z => nonlinear w (hr z) (S z) D (B z) (Bhat z)
      (E₀ z) (E₁ z) (f z) (v z)) :=
  nonlinear_tracked_local w hr D hS (fun _ => ⟨L,Filter.Eventually.of_forall hL⟩)
    hB hBhat hf hv hr' hs hf' hv' he he' he₁

end Family
end GsqgSingular.LateAnalytic

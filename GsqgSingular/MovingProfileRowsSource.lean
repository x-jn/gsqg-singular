/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.MovingProfileOnCell
public import GsqgSingular.GraphLevelLatticeSheetRows
public import GsqgSingular.LateIterationResponse
public import GsqgSingular.LateIterationScale
public import GsqgSingular.LateAnalyticSafe
public import GsqgSingular.LateProfileDiscrepancy
public import GsqgSingular.PacketBudgetCarrierMoving

@[expose] public section

/-! # The finite iteration satisfies the two physical source identities -/

noncomputable section
open Set
open scoped ENNReal
namespace GsqgSingular.MovingProfile

open Propagator Horizontal Horizontal.VerticalJet
open LateGraph LateIteration
open LateGraph.Moving.Stretch (data finiteKernel)
open PacketBudget (cap mass radius rounds taper_window)
open StripTimes (q nextScale)
open GraphLevel (Event signedDensity bands)
open LateProfile.Forcing (stream)
open LateProfile.Lattice (ExactSource)
open YoungStrip.Late (repeated)
open EarlyKernel (Gd)

set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 2000000
set_option maxRecDepth 8000

variable {α ε Q E H M l k A t β B c : ℝ} {φ σ ν : ℝ → ℝ} {m : ℕ}
  {θ Ψb : Field} {Zb : Event → ℝ}

theorem rows_source (w : StripProfile α ε φ) (hm : 0 < m)
    (hp : GraphKernel.ProfileJet ε m (signedProfile φ) Q)
    (D : Motion (nextScale l) E) (p r : ℕ)
    (f : Packet α ε m p r D H M)
    (Bhat : C((D.clock α p r).Time,ℝ))
    (E₀ E₁ V X : Packet α ε m p r D H M → Packet α ε m p r D H M)
    (u : InitialRow α ε m p r D H M)
    (hd : 8 ≤ radius α 20 l)
    (hf : YoungStrip.Late.Fits α A H l) (hk : 0 < k) (hK : k ≤ q l ^ A)
    (hθ : PreparedYoung.confined (q l ^ 2) θ)
    (hs : σ t ∈ Icc D.s 0) (hν : ν t ≠ 0)
    (hFreq : (D.stretch α p r).lam ⟨σ t,hs⟩ = k)
    (hβ : β = ν t * Bhat ⟨σ t,hs⟩) :
    let P := D.clock α p r
    let G := grid H l
    let N := rounds (mass M l)
    let d := radius α 20 l
    let S := physical w hm hp p r taper_window D H M
      (LateIteration.potential w hm hp taper_window D Bhat E₀ E₁ f) V X
    let s : P.Time := ⟨σ t,hs⟩
    let Ψ := Ψb + repeated G k (PreparedYoung.potential α d θ)
    S.residual u = u.f →
    (∀ j < N, CutBound G (radius α 30 l) (j+1) m (cap M l) P.base B c) →
    Horizontal.Capped.Hermitian f →
    (∀ j ≤ N, Horizontal.Capped.Hermitian (S.run u j).v) →
    LateAnalytic.Safe (D.stretch α p r) f →
    (∀ j ≤ N, LateAnalytic.Safe (D.stretch α p r) (f + (S.run u j).v)) →
    (∀ j ≤ N, LateAnalytic.Exterior s k (ν t) E₀ E₁ f (S.run u j).v Ψ Ψb) →
    (∀ j ≤ N, (S.run u j).Derivatives) →
    (∀ x, ∀ y ∈ bands ε, Zb ((t,x),y) = Capped.field f s (x,y)) →
    ExactSource S u σ ν Zb N t s (Gd α d) (signedDensity φ)
      k β (stream α d Ψb θ) Ψb := by
  intro P G N d S s Ψ hinit hcut hF hV h₀ h₁ he hder hb
  let A' := finiteKernel (data w hm hp) taper_window d
  have hker : GraphKernel.Agrees (Gd α d) A'.α A'.c A'.χ :=
    GraphKernel.agrees_cutoff _ _ taper_window.one hd
  exact GraphLevel.Lattice.sheet_rows (κ := Gd α d) (t := t) (l := k) (β := β)
    (ν := ν) (σ := σ) (f := f) (b := Zb) (Ψb := Ψb) (Ψper := Ψ)
    (Ψ := stream α d Ψb θ) (E₀ := E₀) (E₁ := E₁) (N := N)
    w (LateAnalytic.motion_bound D α p r) A' D.shearPath Bhat S rfl rfl rfl hker
    u hinit hcut hF hV h₀.1 (fun j hj => (h₁ j hj).1)
    hs hFreq hν hβ he (fun j hj => (hder j hj).1) hb (G.period/2)
    (fun _ hx y => physical_cell hf hk hK hd hθ Ψb hx y)

end GsqgSingular.MovingProfile
end

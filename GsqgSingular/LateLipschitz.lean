/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.LateLipschitzCombine
public import GsqgSingular.LateGraphOperator

@[expose] public section

/-!
# Lipschitz estimate for the late packet

This is the difference estimate in (pk:lip), with the actual physical
graph observation, compact kernel, two exterior maps and complete
integer lattice. The constant is chosen before the exterior motion,
the packet scale and the two perturbations.
-/

noncomputable section
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 800000
open Set Real
open scoped ENNReal
namespace GsqgSingular.LateLipschitz
open scoped LateGraph.Moving
open Horizontal Horizontal.VerticalJet Horizontal.Capped LateGraph Propagator

open Filter StripTimes PacketBudget
open LateGraph.Moving.Stretch (data finiteKernel)
open PreparedYoung (Strong)
open PreparedYoung.Packet (highSize)
open Carrier.Principal (InTime)
open Band (density Scales)

variable {I : LateGraph.Range} {α d E ε R Q C D B δ c₁ M H U : ℝ}
  {φ χ : ℝ → ℝ} {m : ℕ}

def lip (I : LateGraph.Range) (w : StripProfile α ε φ) (hm : 0 < m)
    (hp : GraphKernel.ProfileJet ε m (signedProfile φ) Q) (B U C D δ : ℝ) :=
  constant I m (data w hm hp).cost (backgroundSize I m B U C D) δ

theorem lip_pos (I : LateGraph.Range) (w : StripProfile α ε φ) (hm : 0 < m)
    (hp : GraphKernel.ProfileJet ε m (signedProfile φ) Q) (U : ℝ)
    (hB : 0 ≤ B) (hC : 0 ≤ C) (hD : 0 ≤ D) (hδ : 0 ≤ δ) :
    0 < lip I w hm hp B U C D δ :=
  constant_pos I m (data w hm hp).cost_nonneg (backgroundSize_nonneg I m U hB hC hD) hδ

theorem pk_lip (I : LateGraph.Range) (hd : 0 < d)
    (w : StripProfile α ε φ) (σ : Scales (α-1) R ε) (hm : 0 < m)
    (hp : GraphKernel.ProfileJet ε m (signedProfile φ) Q) (hχ : GraphKernel.Window χ)
    (hB : 0 ≤ B) (hc : 0 < c₁) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (E M H U δ : ℝ) (b c p : ℕ) :
    ∀ᶠ l : ℝ in atTop, ∀ W : Motion (nextScale l) E, W.f ∈ Icc I.lo I.hi → d ≤ W.c₀ →
      let P := W.clock α b c
      let S := W.stretch α b c
      let G := grid H l
      let K := cap M l
      let Δ := radius α 30 l
      let O := observation w σ m
      ∀ (hr : P.r₀ ≤ 1) (Bhat : C(Icc W.s 0,ℝ)), ‖W.shearPath - Bhat‖ ≤ epsilon l ^ 2 →
      ∀ (hK : 0 ≤ K), CutBound G Δ 0 (m+1) K P.base B c₁ →
      ∀ (V : C(P.Time,Jet (domain ε) (m+1))) (u : Jet (domain ε) (m+1)),
        InTime P p u V → ‖u‖ ≤ U →
      ∀ f y : P.Paths G K (domain ε) m,
        Strong P S C (highSize P l) f → Strong P S D (highSize P l) y →
      let x := leading P G hK Δ w.width w.thin V + y
      LateIteration.PlainSmall S f (1/128) ∧ LateIteration.PlainSmall S x (1/128) ∧
      ∀ (E₀ E₁ : P.Paths G K (domain ε) m → P.Paths G K (domain ε) m),
        PreparedOld.Late.Control P ε M H l m E₀ → PreparedYoung.Controlled P α l m δ O E₁ (f+x) →
      let N := LateAnalytic.nonlinear w hr S (finiteKernel (data w hm hp) hχ (radius α 20 l))
        W.shearPath Bhat E₀ E₁ f
      ∀ z₁ z₂ : P.Paths G K (domain ε) m,
        (P.Z O).mass z₁ ≤ nextScale l ^ (-ballPower α m) →
        (P.Z O).mass z₂ ≤ nextScale l ^ (-ballPower α m) →
        P.Y O (N (x+z₁) - N (x+z₂)) ≤
          lip I w hm hp B U C D δ / nextScale l * (P.Z O).mass (z₁-z₂) := by
  have h := prepare I hd w.lower w.upper hc hB C D U E b c m p w.width w.thin
  have he := estimate (V := Hyperplane.FullGraph (density φ)) I hd w E b c m
    (backgroundSize_nonneg I m U hB hC hD) M H δ
  have ha' := prepared_plain I hd α E b c m (backgroundSize_nonneg I m U hB hC hD)
  filter_upwards [h,he,ha'] with l ha hs hplain W hW hd' P S G K Δ O hr Bhat hBhat hK hb V u hv hu f y hf
    hy x
  obtain ⟨hf',hx,hg⟩ := ha W hW hd' hK hb V u hv hu f y hf hy
  refine ⟨hplain W hW hd' f hf',hplain W hW hd' x hx,?_⟩
  intro E₀ E₁ ho h₁
  exact hs W hW hd' O (finiteKernel (data w hm hp) hχ (radius α 20 l))
    (observation_norm w σ) hr Bhat hBhat E₀ E₁ f x ho h₁ hf' hx hg

end GsqgSingular.LateLipschitz

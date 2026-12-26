/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.LateLipschitz
public import GsqgSingular.LateIterationResponse
public import GsqgSingular.PreparedYoungFixed
public import GsqgSingular.LateGraphUniformCut

@[expose] public section

/-!
# The prepared finite carrier in the moving packet estimate

The same high principal trajectory supplies the two leading modes and
the primitive in the error. The polynomial harmonics are taken from the
carrier solution. The bound on the slow graph is the direct output of
the estimate at one order higher.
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

open Filter StripTimes PacketBudget Carrier Carrier.Lift
open PreparedYoung (Strong)
open PreparedYoung.Packet (vZero vRest vZero_eq highSize restCharge)
open Carrier.Principal (InTime down)
open Band (Scales)

variable {I : LateGraph.Range} {α d E ε R Q T δ M H U l : ℝ}
  {φ χ : ℝ → ℝ} {m p i : ℕ}

theorem slow_bound (P : Moving) (S : P.Stretch) {K : ℝ} {G : Grid}
    {f : P.Paths G K (domain ε) m}
    (hf : Strong P S (m+1:ℝ) (fun _ => epsilon l ^ 3) f)
    (he : epsilon l ≤ 1) : Strong P S (m+1:ℝ) (highSize P l) f := by
  refine hf.mono le_rfl fun t => le_trans ?_ (show epsilon l ^ 2 ≤ highSize P l t from ?_)
  · rw [pow_succ]
    exact mul_le_of_le_one_right (sq_nonneg _) he
  unfold highSize
  apply le_add_of_nonneg_right
  split
  · exact le_rfl
  exact (PreparedYoung.Packet.square_pos ..).le

theorem carrier_uniform (I : LateGraph.Range)
    (w : StripProfile α ε φ) (σ : Scales (α-1) R ε) (hm : 0 < m)
    (hp : GraphKernel.ProfileJet ε m (signedProfile φ) Q) (hχ : GraphKernel.Window χ)
    (hq : GraphKernel.ProfileJet ε ((m+1)+(m+1)+1)
      (fun t => (GraphLevel.signedDensity φ t : ℂ)) T)
    (hδ : 0 ≤ δ) (U : ℝ) (p : ℕ)
    (D : coefficientData) (hn : ∀ a, ∀ z ∈ pairs p, 0 ≤ D a z) :
    ∃ C : ℝ, 0 < C ∧ ∀ {d H M : ℝ}, 0 < d → 0 ≤ H → 0 ≤ M → ∀ (E : ℝ) (b c i : ℕ),
    ∀ᶠ l : ℝ in atTop, ∀ W : Motion (nextScale l) E, W.f ∈ Icc I.lo I.hi → d ≤ W.c₀ →
      let P := W.clock α b c
      let S := W.stretch α b c
      let G := grid H l
      let K := cap M l
      let Δ := radius α 30 l
      let O := observation w σ m
      ∀ Bhat : C(Icc W.s 0,ℝ), ‖W.shearPath - Bhat‖ ≤ epsilon l ^ 2 →
      ∀ (V : C(P.Time,Jet (domain ε) (m+1))) (u : Jet (domain ε) (m+1)),
        InTime P i u V → ‖u‖ ≤ U →
      ∀ (F : ℝ → ℂ) (Z : Coeff)
        (s : Solution α ε W.f (nextScale l^(-40:ℝ)) φ F p Z)
        (r : Region α ε W.f φ), Resolves α ε W.f (nextScale l^(-40:ℝ)) φ →
        Entries p ε (nextScale l^(-40:ℝ)) Z D →
      ∀ f : P.Paths G K (domain ε) m, Strong P S (m+1:ℝ) (fun _ => epsilon l ^ 3) f →
      let x := vZero P G K m s r (sq_nonneg _) Δ (down (show 0+m ≤ m+1 by omega) V)
      LateIteration.PlainSmall S f (1/128) ∧ LateIteration.PlainSmall S x (1/128) ∧
      ∀ (E₀ E₁ : P.Paths G K (domain ε) m → P.Paths G K (domain ε) m),
        PreparedOld.Late.Control P ε M H l m E₀ → PreparedYoung.Controlled P α l m δ O E₁ (f+x) →
      let N := LateIteration.potential w hm hp hχ W (b := b) (c := c) (H := H) (M := M)
        Bhat E₀ E₁ f
      ∀ z₁ z₂ : P.Paths G K (domain ε) m,
        (P.Z O).mass z₁ ≤ nextScale l ^ (-ballPower α m) →
        (P.Z O).mass z₂ ≤ nextScale l ^ (-ballPower α m) →
        P.Y O (N (x+z₁) - N (x+z₂)) ≤ C / nextScale l * (P.Z O).mass (z₁-z₂) := by
  have hρ : 0 < I.hi/16 := div_pos (I.pos.trans_le I.upper) (by norm_num)
  obtain ⟨B,c₁,hB,hc,hc'⟩ := pk_cut_uniform
  let D' := restCharge I α T U (B (m+1)) p D m
  have hD : 0 ≤ D' := le_max_left ..
  have hC : 0 ≤ (m+1:ℝ) := by positivity
  refine ⟨_,lip_pos I w hm hp U (hB (m+1)).le hC hD hδ,?_⟩
  intro d H M hd hH hM E b c i
  have hcut := hc' w.lower w.upper hH hM hρ
  have h := pk_lip I hd w σ hm hp hχ (hB (m+1)).le hc hC hD E M H U δ b c i
  filter_upwards [h,hcut,PreparedYoung.Packet.favorable w.lower w.upper hd E i]
    with l hl ht ha W hW hd' P S G K Δ O Bhat hBhat V u hv hu F Z s r res hz f hf x
  have hK : 0 ≤ K := sq_nonneg _
  have hb := (ht (m+1) 0 (Nat.zero_le _)).mono hK
    (show P.base ≤ I.hi/16 from div_le_div_of_nonneg_right hW.2 (by norm_num))
  have hy := PreparedYoung.Packet.fixed_strong I W b c hW hd' ha s r hK V res hn hz hq hv hu hb
  have hf' := slow_bound P S hf ha.2.2.2.2
  have he : x = leading P G hK Δ w.width w.thin V +
      vRest P G K m s r hK Δ (down (show 0+m ≤ m+1 by omega) V) :=
    vZero_eq P G K m s r hK Δ (down (show 0+m ≤ m+1 by omega) V)
  rw [he]
  exact hl W hW hd' (LateAnalytic.motion_bound W α b c) Bhat hBhat hK hb V u hv hu f _ hf' hy

theorem carrier (I : LateGraph.Range) (hd : 0 < d)
    (w : StripProfile α ε φ) (σ : Scales (α-1) R ε) (hm : 0 < m)
    (hp : GraphKernel.ProfileJet ε m (signedProfile φ) Q) (hχ : GraphKernel.Window χ)
    (hq : GraphKernel.ProfileJet ε ((m+1)+(m+1)+1)
      (fun t => (GraphLevel.signedDensity φ t : ℂ)) T)
    (hH : 0 ≤ H) (hM : 0 ≤ M) (hδ : 0 ≤ δ) (E U : ℝ) (b c p i : ℕ)
    (D : coefficientData) (hn : ∀ a, ∀ z ∈ pairs p, 0 ≤ D a z) :
    ∃ C : ℝ, 0 < C ∧
    ∀ᶠ l : ℝ in atTop, ∀ W : Motion (nextScale l) E, W.f ∈ Icc I.lo I.hi → d ≤ W.c₀ →
      let P := W.clock α b c
      let S := W.stretch α b c
      let G := grid H l
      let K := cap M l
      let Δ := radius α 30 l
      let O := observation w σ m
      ∀ Bhat : C(Icc W.s 0,ℝ), ‖W.shearPath - Bhat‖ ≤ epsilon l ^ 2 →
      ∀ (V : C(P.Time,Jet (domain ε) (m+1))) (u : Jet (domain ε) (m+1)),
        InTime P i u V → ‖u‖ ≤ U →
      ∀ (F : ℝ → ℂ) (Z : Coeff)
        (s : Solution α ε W.f (nextScale l^(-40:ℝ)) φ F p Z)
        (r : Region α ε W.f φ), Resolves α ε W.f (nextScale l^(-40:ℝ)) φ →
        Entries p ε (nextScale l^(-40:ℝ)) Z D →
      ∀ f : P.Paths G K (domain ε) m, Strong P S (m+1:ℝ) (fun _ => epsilon l ^ 3) f →
      let x := vZero P G K m s r (sq_nonneg _) Δ (down (show 0+m ≤ m+1 by omega) V)
      LateIteration.PlainSmall S f (1/128) ∧ LateIteration.PlainSmall S x (1/128) ∧
      ∀ (E₀ E₁ : P.Paths G K (domain ε) m → P.Paths G K (domain ε) m),
        PreparedOld.Late.Control P ε M H l m E₀ → PreparedYoung.Controlled P α l m δ O E₁ (f+x) →
      let N := LateIteration.potential w hm hp hχ W (b := b) (c := c) (H := H) (M := M)
        Bhat E₀ E₁ f
      ∀ z₁ z₂ : P.Paths G K (domain ε) m,
        (P.Z O).mass z₁ ≤ nextScale l ^ (-ballPower α m) →
        (P.Z O).mass z₂ ≤ nextScale l ^ (-ballPower α m) →
        P.Y O (N (x+z₁) - N (x+z₂)) ≤ C / nextScale l * (P.Z O).mass (z₁-z₂) := by
  obtain ⟨C,hC,h⟩ := carrier_uniform I w σ hm hp hχ hq hδ U p D hn
  exact ⟨C,hC,h hd hH hM E b c i⟩

end GsqgSingular.LateLipschitz

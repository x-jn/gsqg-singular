/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.OldFlowQuietPlateau

@[expose] public section

/-!
# Uniform alternative for one-strip choices

After the data class has been fixed, the smooth-survival branch forces
a contact on a fixed compact subinterval of physical time before the
horizon, for every sufficiently large truncation. The same finite set
of labels contains all possible derivative and plateau obstructions.
At the other labels only the box comparison may saturate.
-/

noncomputable section
namespace GsqgSingular.OldFlow
open Set Filter FrameChain Scales FiniteHistory
open TrialUpdate (Domain Entry agrees)
open TrialInitial (OutputBound)
open TrialChoice (Projected Row spectral charts Seeds Selects)
set_option maxRecDepth 4096
set_option maxHeartbeats 600000

variable {α b first c C τ c₀ m A e D κ U β M B : ℝ} {d : WaveBounds} {φ : ℝ → ℝ}

def Classified {K : ℕ → ℝ} {s : Domain α b first c C K → ℝ → Path → Prop}
    {r : ℕ → Domain α b first c C K → Stage b → ℝ → Path → Prop}
    (ha : 1 < α) (hu : α < 2) (B Λ M A τ β m c₀ R V : ℝ) (N I n : ℕ)
    (d : WaveBounds) (H J : ℕ → ℝ) (o : ℕ → Entry (Domain α b first c C K) b) : Prop :=
  (∃ x, agrees n o x) ∧ ∀ x, agrees n o x →
    let y := fun i => (o i).y x
    let f := fun i => ((o i).wave x).f
    ∃ g W S, Row ha hu B n s r M A m d H J o x g W ∧
      PathWindow ha hu B S Λ β m c₀ R n x y f W ∧
      Early ha hu B S τ β m V N n x y W ∧
      ∀ i < n, Obstruction ha hu B S (β+3) m n x y W i →
        i < I ∨ RecoveryEnergy.boxScore ha hu B m n x y W i S = 1

set_option maxHeartbeats 3000000 in
theorem uniform_alternative (ha : 1 < α) (hu : α < 2) (hd : d.good)
    (hc : 0 < c) (hc' : c ≤ 1) (hC : 1 ≤ C) (hA : 1 ≤ A)
    (ht : 0 < τ) (ht' : τ ≤ 1) (h₀ : 0 < c₀) (h₀' : c₀ ≤ 1)
    (hβ : 1 ≤ β) (hm : β+5 ≤ m) (he : 0 < e) (he' : e ≤ 1/10)
    (hp : Band.Bump e φ) (hκ : 0 < κ) (hD : 0 ≤ D) (hU : 0 ≤ U)
    (R : ℝ) :
    ∃ Λ > 0, ∀ J : ℕ → ℝ, ∀ᶠ b : ℝ in atTop,
    ∀ {M f : ℝ} (H P : ℕ → ℝ),
      laws d α b c C τ c₀ → M ≤ 2*A → f ∈ Icc d.lo d.hi →
      Seeds ha hu d b c C e D κ M f φ H →
      let first := f/(FirstScale.waveCount α (L b 0) : ℝ)
      ∃ K : ℕ → ℝ, (∀ i, 1 ≤ K i) ∧ (∀ i, H i ≤ K i) ∧ OutputBound b m P J K ∧
      (Failure α b first c C K ∨ Survives α b first c C K ∧
        ∃ V > 0, ∃ N I : ℕ, 0 < N ∧ 0 < gap b τ N ∧
        ∀ n ≥ N, ∀ B > clockCap α b first c C (budget d c₀ C) (β+3) n,
        ∀ r : ℕ → Domain α b first c C K → Stage b → ℝ → Path → Prop,
          let s := spectral (b:=b) (first:=first) (c:=c) (C:=C) (K:=K) ha hu B e D κ φ n
          let p := charts e U κ c₀ φ r
          let system := Projected ha hu B n s p M A m τ c₀ d H J
          (∀ i < n, Selects d τ c₀ A J P p i) →
          (∃ o, system o) ∧ ∀ o, system o →
            Classified (s:=s) (r:=p) ha hu B Λ M A τ β m c₀ R V N I n d H J o) := by
  obtain ⟨Λ,hΛ,h⟩ := forced_or_failure ha hu hd hc hc' hC hA ht ht' h₀ h₀'
    hβ hm he he' hp hκ hD hU R
  refine ⟨Λ,hΛ,?_⟩
  intro J
  filter_upwards [h J,TrialInitial.fits ha (by linarith : 1 ≤ m),TrialChoice.seed_width ha hu hd,
    eventually_ge_atTop (800:ℝ),RecoveryEnergy.Geometry.cutoff_horizon ha hu]
    with b hh hfit hwidth hb hroom
  intro M f H P hl hM hf hseed first
  obtain ⟨hf₀,hf₁,_⟩ := hwidth _ hf
  obtain ⟨K,hK,hw,hcap⟩ := TrialInitial.common_cap (by linarith : 0 < b) m H J P
  refine ⟨K,hK,hw,hcap,?_⟩
  rcases hh hl hf₀ hf₁ hK with hfail | ⟨hs,V,hV,N,hN,hgap,hforce⟩
  · exact Or.inl hfail
  obtain ⟨I,hI⟩ := eventually_atTop.1 (hs.high_box ha hu hb hf₀ hf₁ hc hV hroom)
  refine Or.inr ⟨hs,V,hV,N,I,hN,hgap,?_⟩
  intro n hn B hB r s p system hsel
  refine ⟨selected_system hd (by linarith) ht ht' h₀ hl hf₀ hf₁ rfl hK hw hcap hfit hseed r
    hsel B,?_⟩
  intro o ho
  obtain ⟨hex,hall⟩ := hforce n hn B hB o hM ho
  refine ⟨hex,?_⟩
  intro x hx y f
  obtain ⟨g,W,S,hrow,hwin,hearly⟩ := hall x hx
  refine ⟨g,W,S,hrow,hwin,hearly,?_⟩
  intro i hi hobs
  rcases lt_or_ge i I with hlt | hle
  · exact Or.inl hlt
  exact Or.inr (hI i hle hi hβ (ho.growth_at hl x) hrow.placed hwin hearly hobs)

end GsqgSingular.OldFlow
end

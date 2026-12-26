/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.OldFlowAlternative

@[expose] public section

/-!
# The remaining finite test, stated for one-strip choices

The derivative caps are chosen independently of the length and the
clock. The changing relation at each step may remember any additional
information used to construct a packet.
-/

noncomputable section
namespace GsqgSingular.OldFlow
open Set Filter FrameChain Scales FiniteHistory
open TrialUpdate (Domain Entry agrees)
open TrialInitial (Fit extent blur OutputBound)
open TrialChoice (Projected Row spectral charts Seeds Selects)
open StripLimit (SymmetricSingularity SingularLimit)
set_option maxRecDepth 4096

variable {α b first c C τ c₀ m A e D κ U β M B f : ℝ} {d : WaveBounds} {φ : ℝ → ℝ}
    {K H J P : ℕ → ℝ} {n : ℕ} {ha : 1 < α} {hu : α < 2}

set_option maxHeartbeats 1200000 in
theorem selected_system (hd : d.good) (hb : 40 ≤ b) (ht : 0 < τ) (ht' : τ ≤ 1)
    (h₀ : 0 < c₀) (hl : laws d α b c C τ c₀)
    (hf : 0 < first) (hf' : first ≤ 1)
    (heq : first = f/(FirstScale.waveCount α (L b 0) : ℝ))
    (hK : ∀ i, 1 ≤ K i) (hw : ∀ i, H i ≤ K i) (hcap : OutputBound b m P J K)
    (hfit : ∀ i, Fit (extent α b i) (blur b m i) (w b i))
    (hseed : Seeds ha hu d b c C e D κ M f φ H)
    (r : ℕ → Domain α b first c C K → Stage b → ℝ → Path → Prop)
    (hsel : ∀ i < n, Selects d τ c₀ A J P (charts e U κ c₀ φ r) i) (B : ℝ) :
    ∃ o, Projected ha hu B n (spectral ha hu B e D κ φ n) (charts e U κ c₀ φ r)
      M A m τ c₀ d H J o := by
  subst first
  obtain ⟨g,hg,hg'⟩ := hseed K B n
  refine exists_chain hd (zero_lt_one.trans ha) ht.le ht' h₀ hl
    (TrialChoice.initial ha hu B n (spectral ha hu B e D κ φ n) ht.le ht' hf hf' hw hg hg') ?_
  intro i hi
  exact TrialChoice.next (charts e U κ c₀ φ r) ha hu B n hb ht.le ht' hf hf' hK hcap (hfit i)
    (hsel i hi)

set_option maxHeartbeats 2600000 in
theorem models_alternative (ha : 1 < α) (hu : α < 2) (hd : d.good)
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
      ∀ r : ℕ → ℝ → ℕ → Domain α b first c C K → Stage b → ℝ → Path → Prop,
        let cap := clockCap α b first c C (budget d c₀ C) (β+3)
        let s := fun (n : ℕ) (B : ℝ) => spectral (b:=b) (first:=first) (c:=c) (C:=C)
          (K:=K) ha hu B e D κ φ n
        let p := fun n B => charts e U κ c₀ φ (r n B)
        (∀ n B, cap n < B → ∀ i < n, Selects d τ c₀ A J P (p n B) i) →
        (∃ (Bₙ : ℕ → ℝ) (z : ℕ → Domain α b first c C K),
          SingularLimit α (T b) (fun n => datum n (z n))
            (fun n => Clock.transported ha hu.le (Bₙ n) (datum n (z n))) ∧
          SymmetricSingularity α (T b)) ∨
        ∃ n > 0, ∀ B > cap n,
          let system := Projected ha hu B n (s n B) (p n B) M A m τ c₀ d H J
          (∃ o, system o) ∧ ∀ o, system o →
            Stops (s:=s n B) (r:=p n B) (H:=H) (J:=J) ha hu B Λ M A β m c₀ R n d o := by
  obtain ⟨Λ,hΛ,h⟩ := alternative ha hu hd hc hc' hC hA ht ht' h₀ h₀'
    hβ hm he he' hp hκ hD hU R
  refine ⟨Λ,hΛ,?_⟩
  intro J
  filter_upwards [h J,TrialInitial.fits ha (by linarith : 1 ≤ m),
    TrialChoice.seed_width ha hu hd,eventually_ge_atTop (40:ℝ)] with b hh hfit hwidth hb
  intro M f H P hl hM hf hseed first
  obtain ⟨hf₀,hf₁,_⟩ := hwidth _ hf
  obtain ⟨K,hK,hw,hcap⟩ := TrialInitial.common_cap (by linarith : 0 < b) m H J P
  refine ⟨K,hK,hw,hcap,?_⟩
  intro r cap s p hsel
  have hsys (n : ℕ) (B : ℝ) (hB : cap n < B) :
      ∃ o, Projected ha hu B n (s n B) (p n B) M A m τ c₀ d H J o :=
    selected_system hd hb ht ht' h₀ hl hf₀ hf₁ rfl hK hw hcap hfit hseed (r n B) (hsel n B hB) B
  have hpick (n : ℕ) : ∃ B > cap n,
      ∃ o, Projected ha hu B n (s n B) (p n B) M A m τ c₀ d H J o :=
    ⟨cap n + 1,lt_add_one _,hsys n _ (lt_add_one _)⟩
  rcases hh r hl hf₀ hf₁ hK hM hpick with hs|⟨n,hn,_,hstop⟩
  · exact Or.inl hs
  · exact Or.inr ⟨n,hn,fun B hB => ⟨hsys n B hB,hstop B hB⟩⟩

end GsqgSingular.OldFlow
end

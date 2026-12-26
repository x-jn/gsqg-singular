/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.GraphLevelLatticeTrace
public import GsqgSingular.GraphLevelLatticeProjected

@[expose] public section

/-!
# Adding a projected response to the background graph

The identity for the nonlinear source is imposed on the complete
lattice. The selected response alone uses the projection. After the
two derivatives are added the only discrepancy is the discarded part
of that source, with the exact physical clock factor.
-/

noncomputable section
open Set
open scoped ENNReal
namespace GsqgSingular.GraphLevel.Lattice
open Horizontal Horizontal.Capped Horizontal.VerticalJet
open Propagator (StripProfile signedProfile)
open Hyperplane (Schedule)
open WeightedStep (IsResponse)

variable {a ε α d Q : ℝ} {m n : ℕ} {G : Grid} {K J : ℝ≥0∞}
    {W V : Weights (Window a)} {φ : ℝ → ℝ}
    (w : StripProfile α ε φ) (S : Schedule a 0 d)
    {u z H F : Space G K W (domain ε) m} {D B : Space G J V (domain ε) m}
    {I : Set ℤ} {s : Window a}

set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 580000

def FullSource (s : Window a) (H z F : Space G K W (domain ε) m)
    (D B : Space G J V (domain ε) m) : Prop :=
  ∀ i, (↑(W.ω s / S.lam s) : ℂ) • coeff H i s +
    (mode w m (S.lam s*G.freq i) (S.shear s) (coeff z i s) + coeff F i s) =
      coeff D i s + coeff B i s

theorem select_balance (hp : GraphKernel.ProfileJet ε m (signedProfile φ) Q)
    (hl : S.lam s ≠ 0) (I : Set ℤ) (hf : FullSource w S s H z F D B) :
    Balance s (S.lam s) I (H + scaledSource w S hp z (selected I F)) F D B := by
  have hr : (↑(W.ω s / S.lam s) : ℂ) * ↑(S.lam s / W.ω s) = 1 := by
    rw [← Complex.ofReal_mul,show W.ω s / S.lam s * (S.lam s / W.ω s) = 1 from
      by field_simp [(W.ω_pos s).ne'],Complex.ofReal_one]
  intro i
  rw [coeff_add,add_apply,smul_add,scaledSource_coeff,smul_smul,hr,one_smul,
    coeff_sub,sub_apply,← hf i]
  abel

theorem assemble (hp : GraphKernel.ProfileJet ε m (signedProfile φ) Q)
    {hn : n+1 ≤ m} (hu : Evolves u (dx hn H))
    (hz : ∀ i, IsResponse w S (G.freq i) (coeff (selected I F) i) (coeff z i)) :
    Evolves (u+z) (dx hn (H + scaledSource w S hp z (selected I F))) := by
  rw [map_add]
  exact hu.add (evolves_of_atoms w S hp hn hz)

variable {T : Set ℝ} {σ lam : ℝ → ℝ} {t ν β : ℝ}
    {κ : ℝ → ℝ → ℝ} {Ψ : Field}

/-- A horizontal constant in the potential changes no graph velocity.
One may verify the complete source identity only on nonzero modes. -/
theorem source_of_nonzero (ha : a ≤ 0) {l : ℝ}
    (hB : SourceTrace ha u B s l ν β Ψ)
    (h : ∀ i : ℤ, i ≠ 0 → (↑(W.ω s / S.lam s) : ℂ) • coeff H i s +
      (mode w m (S.lam s*G.freq i) (S.shear s) (coeff z i s) + coeff F i s) =
        coeff D i s + coeff B i s) :
    ∃ B' : Space G J V (domain ε) m,
      SourceTrace ha u B' s l ν β Ψ ∧ FullSource w S s H z F D B' := by
  let v := (↑(W.ω s / S.lam s) : ℂ) • coeff H 0 s +
    (mode w m (S.lam s*G.freq 0) (S.shear s) (coeff z 0 s) + coeff F 0 s) -
      (coeff D 0 s + coeff B 0 s)
  let C := ContinuousMap.const (Window a) v
  refine ⟨B + place G J V 0 C,?_,?_⟩
  · intro y
    obtain ⟨c,hc⟩ := hB y
    refine ⟨c-ν*(value 0 v y).re,fun x => ?_⟩
    have hv : graph ha (place G J V 0 C) ((s,x),y) = (value 0 v y).re := by
      rw [graph_eq,synth_place]
      simp [phase,C]
    rw [hc x,graph_add,hv]
    ring
  · intro i
    rw [coeff_add,coeff_place,add_apply]
    by_cases hi : i = 0
    · subst i
      rw [ite_eq_left rfl]
      change _ = coeff D 0 s + (coeff B 0 s + v)
      unfold v
      abel
    · rw [ite_eq_right hi,zero_apply,add_zero]
      exact h i hi

/-- The same statement applies to the full kernel and to its cutoff.
The path v realizes the complete graph at scale λ, while the unknowns
and their time derivatives may use a different scale ω. -/
theorem selected_residual (A : KernelData ε m) (w : StripProfile A.α ε φ)
    (ha : a ≤ 0) (hσ : MapsTo σ T (Window a)) (ht : t ∈ T)
    (hd : HasDerivWithinAt σ ν T t) (hs : σ t = s.val) (hl : S.lam s = lam t)
    (hl₀ : lam t ≠ 0) {hn : n+1 ≤ m} (hu : Evolves u (dx hn H))
    (hz : ∀ i, IsResponse w S (G.freq i) (coeff (selected I F) i) (coeff z i))
    (hq : A.q = fun y => (signedDensity φ y : ℂ))
    (hκ : GraphKernel.Agrees κ A.α A.c A.χ) (hw : ∀ r, V.w r ≤ 1)
    {v : Space G J V (domain ε) m} (hv : ‖v‖ ≤ 1/32) (hr : Capped.Hermitian v)
    (hω : V.ω s = lam t) (he : ∀ i, coeff (u+z) i s = coeff v i s)
    (hB : SourceTrace ha (u+z) B s (lam t) ν β Ψ)
    (hf : FullSource w S s H z F (((Capped.graph G V A hw).series J).sum v) B) :
    ResidualEquation T ε κ (signedDensity φ) lam (physical ha σ (u+z)) t ν β Ψ
      (error ha I F ν (lam t) s) := by
  obtain ⟨Q,hQ⟩ := GraphKernel.signed_profileJet w.bump m
  have h₁ := assemble w S hQ hu hz
  have h₂ := select_balance w S hQ (show S.lam s ≠ 0 by rw [hl]; exact hl₀) I hf
  rw [hl,← hω] at h₂
  rw [← hω] at hB
  have h₃ := Bracket.of_series A hq hκ hw hv hr he hB h₂
  rw [hω] at h₃
  have hs' : s = ⟨σ t,hσ ht⟩ := Subtype.ext hs.symm
  rw [hs'] at h₃ ⊢
  exact h₁.residual ha hσ ht hd hl₀ h₃

/-- A pointwise source identity can be used directly when the
ingredients have been reconstructed in physical coordinates. -/
def PhysicalSource (ha : a ≤ 0) (α : ℝ) (φ : ℝ → ℝ) (S : Schedule a 0 d)
    (κ : ℝ → ℝ → ℝ) (p : ℝ → ℝ) (u z H F : Space G K W (domain ε) m)
    (s : Window a) (ν β : ℝ) (Ψ : Field) : Prop :=
  ∀ y ∈ bands ε, ∃ c : ℝ, bracket κ p (S.lam s) ν β (slice (graph ha (u+z)) s) Ψ y =
    fun x => ν * (W.ω s / S.lam s * graph ha H ((s,x),y) +
      sourcePotential ha α φ S z F s y x) + c

theorem select_bracket (hp : GraphKernel.ProfileJet ε m (signedProfile φ) Q)
    {ha : a ≤ 0} {p : ℝ → ℝ} (hl : S.lam s ≠ 0) (I : Set ℤ)
    (hf : PhysicalSource ha α φ S κ p u z H F s ν β Ψ) :
    Bracket ha κ p I (u+z) (H + scaledSource w S hp z (selected I F)) F s (S.lam s) ν β Ψ := by
  have hr : W.ω s / S.lam s * (S.lam s / W.ω s) = 1 := by
    field_simp [(W.ω_pos s).ne']
  intro y hy
  obtain ⟨c,hc⟩ := hf y hy
  refine ⟨c,?_⟩
  rw [hc]
  funext x
  let y' : domain ε := ⟨y,bands_eq_domain ε ▸ hy⟩
  have h₁ := graph_scaledSource w S hp z (selected I F) ha s x y'
  have h₂ := sourcePotential_sub (α := α) (φ := φ) S ha I z F s y
  rw [sourcePotential_eq w S hp ha z (selected I F) s hy] at h₂
  have h₃ := congrFun h₂ x
  dsimp only [Pi.sub_apply] at h₃
  dsimp only [y'] at h₁
  rw [graph_add,h₁,h₃,mul_add (W.ω s / S.lam s),
    ← mul_assoc (W.ω s / S.lam s) (S.lam s / W.ω s),hr,one_mul]
  ring

theorem selected_physical (ha : a ≤ 0) {p : ℝ → ℝ}
    (hσ : MapsTo σ T (Window a)) (ht : t ∈ T)
    (hd : HasDerivWithinAt σ ν T t) (hs : σ t = s.val) (hl : S.lam s = lam t)
    (hl₀ : lam t ≠ 0) {hn : n+1 ≤ m} (hu : Evolves u (dx hn H))
    (hz : ∀ i, IsResponse w S (G.freq i) (coeff (selected I F) i) (coeff z i))
    (hf : PhysicalSource ha α φ S κ p u z H F s ν β Ψ) :
    ResidualEquation T ε κ p lam (physical ha σ (u+z)) t ν β Ψ
      (error ha I F ν (lam t) s) := by
  obtain ⟨Q,hQ⟩ := GraphKernel.signed_profileJet w.bump m
  have h₁ := assemble w S hQ hu hz
  have h₂ := select_bracket w S hQ (show S.lam s ≠ 0 by rw [hl]; exact hl₀) I hf
  have hs' : s = ⟨σ t,hσ ht⟩ := Subtype.ext hs.symm
  rw [hl,hs'] at h₂
  rw [hs']
  exact h₁.residual ha hσ ht hd hl₀ h₂

end GsqgSingular.GraphLevel.Lattice

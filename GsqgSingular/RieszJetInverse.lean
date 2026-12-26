/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.RieszJetForced

@[expose] public section

/-!
# The periodic graph inverse on vertical jets

Every row integral is absolutely convergent, and the equation holds on
the closed pair of strips, including all endpoints.
-/

noncomputable section
open Set MeasureTheory Real Filter
namespace GsqgSingular.Riesz
open Band (Bump Scales density both jet_memLp jet_mass jet_eq_of_ae lpCost lpCost_nonneg)
open Horizontal Horizontal.VerticalJet Hyperplane

variable {α L δ R ε k ζ C : ℝ} {φ : ℝ → ℝ} {m : ℕ} {n : ℤ}

def JetEquation (φ : ℝ → ℝ) (α L k ζ : ℝ) (g f : Jet (domain ε) m) : Prop :=
  ∀ z ∈ domain ε, Integrable (foldedRow α L k (value 0 f) z) (both (density φ)) ∧
    (ζ:ℂ) * value 0 f z - graphAction (density φ) α L k (value 0 f) z = value 0 g z

def JetInverse (ε : ℝ) (φ : ℝ → ℝ) (α L k ζ : ℝ) (m : ℕ) (C : ℝ) : Prop :=
  ∀ g : Jet (domain ε) m, ∃ f : Jet (domain ε) m,
    JetEquation φ α L k ζ g f ∧ ‖f‖ ≤ C*‖g‖ ∧ ∀ w, JetEquation φ α L k ζ g w → w=f

theorem JetInverse.weaken {D : ℝ} (h : JetInverse ε φ α L k ζ m C) (hd : C ≤ D) :
    JetInverse ε φ α L k ζ m D := by
  intro g
  obtain ⟨f,hf,hb,hu⟩ := h g
  exact ⟨f,hf,hb.trans (mul_le_mul_of_nonneg_right hd (norm_nonneg _)),hu⟩

theorem jet_equation_iff (s : Scales (α-1) R ε) (p : Bump ε φ)
    (hL : 10*π < L) (hδ : 0 < δ) (hper : δ*L = 2*π) (hn : n ≠ 0)
    (g f : Jet (domain ε) m) :
    JetEquation φ α L (δ*n) ζ g f ↔
      GraphResolvent (density φ) α L (δ*n) ζ (value 0 g) (value 0 f) := by
  have hp := p.probability
  have hfin : IsFiniteMeasure (both (density φ)) := by unfold both; infer_instance
  exact ⟨fun he => p.profile.both_domain.mono he,
    GraphResolvent.pointwise s p hL hδ hper hn (jet_memLp _ f)
      (continuousOn_rep _ _) (continuousOn_rep _ _)⟩

theorem jet_inverse_of_weighted (s : Scales (α-1) R ε) (p : Bump ε φ) (m : ℕ) :
    ∃ C > 0, ∀ L, RegularLength φ α R ε L → ∀ δ > 0, δ*L = 2*π →
    ∀ n : ℤ, n ≠ 0 → ∀ ζ : ℝ, ζ ≠ 0 → ∀ K : ℝ, 0 ≤ K →
      WeightedInverse (density φ) α L (δ*n) ζ K →
        JetInverse ε φ α L (δ*n) ζ m (C * (K + (|ζ|+|δ*n|)⁻¹)) := by
  have hp := p.probability
  have hfin : IsFiniteMeasure (both (density φ)) := by unfold both; infer_instance
  obtain ⟨A,hA,ha⟩ := forced_jet s p m
  let M := lpCost (both (density φ))
  have hM : 0 ≤ M := lpCost_nonneg _
  refine ⟨A*(1+M),by positivity,?_⟩
  intro L hL δ hδ hper n hn ζ hζ K hK hs g
  let g₀ := (jet_memLp (both (density φ)) g).toLp (value 0 g)
  have hg : (g₀ : ℝ → ℂ) =ᵐ[both (density φ)] value 0 g := (jet_memLp _ g).coeFn_toLp
  have hgb : ‖g₀‖ ≤ M*‖g‖ := jet_mass _ _
  obtain ⟨f,hf,hb,hu⟩ := hs g₀
  have he := hf.congr hg.symm .rfl
  obtain ⟨v,hv,hv'⟩ := ha L hL δ hδ hper n hn ζ hζ f (value 0 g) ‖g‖
    ⟨g,le_rfl,fun _ _ => rfl⟩ he
  refine ⟨v,(jet_equation_iff s p hL.1 hδ hper hn _ _).mpr (he.congr .rfl hv),
    hv'.trans ?_,?_⟩
  · have hd : 0 ≤ (|ζ|+|δ*n|)⁻¹ := by positivity
    rw [div_eq_mul_inv]
    calc
      _ ≤ A * (K * (M * ‖g‖) + ‖g‖ * (|ζ|+|δ*n|)⁻¹) :=
        mul_le_mul_of_nonneg_left
          (add_le_add (hb.trans (mul_le_mul_of_nonneg_left hgb hK)) le_rfl) hA.le
      _ ≤ _ := by
        have hh : 0 ≤ A * ‖g‖ * (K + M*(|ζ|+|δ*n|)⁻¹) := by positivity
        linarith only [hh]
  intro w hw
  have hw' := (jet_equation_iff s p hL.1 hδ hper hn _ _).mp hw
  let w₀ := (jet_memLp (both (density φ)) w).toLp (value 0 w)
  have hw₀ : (w₀ : ℝ → ℂ) =ᵐ[both (density φ)] value 0 w :=
    (jet_memLp _ w).coeFn_toLp
  have hf₀ : w₀ = f := hu w₀ (hw'.congr hg hw₀)
  rw [hf₀] at hw₀
  exact jet_eq_of_ae s p (hw₀.symm.trans hv.symm)

end GsqgSingular.Riesz

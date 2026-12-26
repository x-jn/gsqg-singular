/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.RieszJetRow

@[expose] public section

/-!
# Resolvent regularity with the true periodic kernel

After normalizing the shift and the frequency, the smooth image integral
enters the forcing. Its cost depends only on the weighted mass of the
solution, regardless of the sign of the shift.
-/

noncomputable section
open Set MeasureTheory Real Filter
open scoped Topology ContDiff
namespace GsqgSingular.Riesz
open Band (Bump Scales density both scalarWave JetBound UniformJets)
open Horizontal Horizontal.VerticalJet Hyperplane

variable {α L δ R ε k ζ w t : ℝ} {φ : ℝ → ℝ} {f g : ℝ → ℂ} {n : ℤ}

def regularPart (φ : ℝ → ℝ) (α δ L k u v w : ℝ) (g f : ℝ → ℂ) (t : ℝ) :=
  inverseDiagonal φ α L u v t * ((w:ℂ) * g t) +
  response φ α L u v t * imagePotential α δ k (scalarWave φ f) t

theorem diagonal_solve (hw : w*ζ ≠ 0) (x y : ℂ) (t : ℝ)
    (h : (ζ:ℂ)*f t - Complex.I*k*(-(shear φ α L t:ℂ)*f t + (x+y)) = g t) :
    f t = inverseDiagonal φ α L (w*ζ) (w*k) t * ((w:ℂ)*g t) +
        response φ α L (w*ζ) (w*k) t * y + response φ α L (w*ζ) (w*k) t * x := by
  have hd := divisor_ne φ α L hw (w*k) t
  rw [← h]
  unfold response inverseDiagonal
  field_simp
  unfold divisor
  push_cast
  ring

theorem GraphResolvent.fixed (s : Scales (α-1) R ε) (p : Bump ε φ)
    (hL : 10*π < L) (hδ : 0 < δ) (hper : δ*L = 2*π) (hn : n ≠ 0)
    (hf : MemLp f 2 (both (density φ))) (hw : w*ζ ≠ 0)
    (h : GraphResolvent (density φ) α L (δ*n) ζ g f) :
    f =ᵐ[both (density φ)] fun z =>
      regularPart φ α δ L (δ*n) (w*ζ) (w*(δ*n)) w g f z +
      lineStep φ (α-1) |δ*n| (response φ α L (w*ζ) (w*(δ*n))) f z := by
  filter_upwards [h,p.profile.both_domain] with z hz hmem
  obtain ⟨h₁,h₂⟩ := foldedRow_decompose s p hL hδ hper hn hmem hf
  have he := hz.2
  rw [graphAction,h₂ (h₁.mp hz.1)] at he
  exact diagonal_solve hw _ _ z he

theorem forced_jet (s : Scales (α-1) R ε) (p : Bump ε φ) (m : ℕ) :
    ∃ C > 0, ∀ L, RegularLength φ α R ε L → ∀ δ > 0, δ*L = 2*π →
    ∀ n : ℤ, n ≠ 0 → ∀ ζ : ℝ, ζ ≠ 0 →
    ∀ (f : FullGraph (density φ)) (g : ℝ → ℂ) (M : ℝ), JetBound ε g m M →
      GraphResolvent (density φ) α L (δ*n) ζ g f →
        ∃ v : Jet (domain ε) m, value 0 v =ᵐ[both (density φ)] f ∧
          ‖v‖ ≤ C * (‖f‖ + M/(|ζ|+|δ*n|)) := by
  obtain ⟨A,hA,ha⟩ := multiplier_jets s p
  obtain ⟨D,hD,hd⟩ := imagePotential_bound s p m
  obtain ⟨U,hU,hu⟩ := regular_jet s p A m
  let K := (2^(m+1)-1)*A m
  have h₂ : 0 ≤ (2:ℝ)^(m+1)-1 := sub_nonneg.mpr (one_le_pow₀ (by norm_num))
  have hK : 0 ≤ K := mul_nonneg h₂ (hA m).le
  refine ⟨U*(1+K+K*D),by positivity,?_⟩
  intro L hL δ hδ hper n hn ζ hζ f g M hg he
  let w := (|ζ|+|δ*n|)⁻¹
  have hw : 0 < w := (unit_coordinates hζ (δ*n)).1
  obtain ⟨hu',he'⟩ := (unit_coordinates hζ (δ*n)).2
  obtain ⟨h₁,h₂⟩ := ha L hL (w*ζ) (w*(δ*n)) hu' he'
  have h₃ := (h₁ m).mul (hg.smul (w:ℂ))
  rw [Complex.norm_real,Real.norm_of_nonneg hw.le] at h₃
  have h₄ := (h₂ m).mul (hd L hL.1 δ hδ hper (δ*n) f)
  have hk : 0 < |δ*n| := abs_pos.mpr (mul_ne_zero hδ.ne' (Int.cast_ne_zero.mpr hn))
  obtain ⟨v,hv,hv'⟩ := hu _ h₂ _ hk f _ _ (h₃.add h₄)
    (he.fixed s p hL.1 hδ hper hn (Lp.memLp f) hu')
  refine ⟨v,hv,hv'.trans ?_⟩
  rw [div_eq_mul_inv,mul_assoc U]
  change U*(K*(w*M)+K*(D*‖f‖)+‖f‖) ≤ U*((1+K+K*D)*(‖f‖+M*w))
  apply mul_le_mul_of_nonneg_left _ hU.le
  have hM := hg.nonneg
  have hh : 0 ≤ K*‖f‖ + (1+K*D)*(M*w) := by positivity
  linarith only [hh]

end GsqgSingular.Riesz

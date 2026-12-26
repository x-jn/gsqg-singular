module

public import GsqgSingular.HyperplaneGraphProjection
public import GsqgSingular.HyperplaneResolvent
public import GsqgSingular.HyperplaneResolventHigh

@[expose] public section

/-!
# Continuous complex-linear resolvents on the full graph

Package both inverse identities and the norm bound as an operator on
the space of all Fourier coefficients. This also allows the inverse
to act on integrable families by composition.
-/

noncomputable section
namespace GsqgSingular.Hyperplane

open MeasureTheory Set
open scoped RealInnerProductSpace
open Band (Scales Profile Space)

variable {ν : Measure ℝ} [IsProbabilityMeasure ν] {q R ε k B ζ C : ℝ}

theorem graphOperator_smul (s : Scales q R ε) (p : Profile ε ν)
    (k B : ℝ) (c : ℂ) (f : FullGraph ν) :
    graphOperator s p k B (c • f) = c • graphOperator s p k B f :=
  graphProjection_smul s p (atFrequency s p k B) c f

theorem complex_inverse (s : Scales q R ε) (p : Profile ε ν)
    (h : ShiftBound (graphOperator s p k B) ζ C) (hC : 0 ≤ C) :
    ∃ T : FullGraph ν →L[ℂ] FullGraph ν, ‖T‖ ≤ C ∧
      (∀ g, ζ • T g - graphOperator s p k B (T g) = g) ∧
      ∀ f, T (ζ • f - graphOperator s p k B f) = f := by
  choose W he hb hu using h
  let T : FullGraph ν →ₗ[ℂ] FullGraph ν := {
    toFun := W
    map_add' := by
      intro x y
      symm
      apply hu
      rw [map_add,smul_add,add_sub_add_comm,he,he]
    map_smul' := by
      intro c x
      rw [RingHom.id_apply]
      symm
      apply hu
      rw [graphOperator_smul,smul_comm ζ c,← smul_sub,he] }
  refine ⟨T.mkContinuous C hb,ContinuousLinearMap.opNorm_le_bound _ hC hb,he,?_⟩
  exact fun f => (hu _ f rfl).symm

theorem graph_inverse (s : Scales q R ε) (p : Profile ε ν) :
    ∃ C > 0, ∀ {μ l n j : ℝ} {x y : Space ν}, Tuned ν q R μ l →
      ⟪Band.e ν,x⟫ = 1 → Band.Mode ν q l 0 μ x y → 2 ≤ n → |j| = 1 ∨ 2 ≤ |j| →
      ∃ T : FullGraph ν →L[ℂ] FullGraph ν, ‖T‖ ≤ C * resolventWeight l μ n j ∧
        ∀ g f : FullGraph ν,
          ResolventEquation ν q (l*j) (n*(l*μ)) g f ↔ f = T g := by
  obtain ⟨C,hC,h⟩ := signed_resolvent s p
  refine ⟨C,hC,?_⟩
  intro μ l n j x y v hx hm hn hj
  have hn' : 0 < n := by linarith only [hn]
  have hl := v.pos s p
  have hμ := v.small.1
  have hz : 0 ≤ n*(l*μ) := by positivity
  have hk := resolventWeight_pos hl hμ hn' j
  obtain ⟨T,ht,he,hu⟩ := complex_inverse s p (h v hx hm hn hj (abs_of_nonneg hz)) (by positivity)
  refine ⟨T,ht,?_⟩
  intro g f
  rw [graph_shift_iff s p]
  constructor
  · intro hf
    rw [← hf,hu]
  · intro hf
    rw [hf,he]

theorem harmonic_inverse (s : Scales q R ε) (p : Profile ε ν) :
    ∃ C > 0, ∀ {μ l n j : ℝ} {x y : Space ν}, Tuned ν q R μ l →
      ⟪Band.e ν,x⟫ = 1 → Band.Mode ν q l 0 μ x y → 2 ≤ n → |j| = 1 ∨ 2 ≤ |j| →
      ∃ T : FullGraph ν →L[ℂ] FullGraph ν, ‖T‖ ≤ C * harmonicWeight μ j ∧
        ∀ F f : FullGraph ν, HarmonicEquation ν q l μ n j F f ↔ f = T F := by
  obtain ⟨C,hC,h⟩ := graph_inverse s p
  have hK := Band.kc_pos s p le_rfl (Band.Bstar_pos s p)
  refine ⟨C * Band.kc ν q 0,mul_pos hC hK,?_⟩
  intro μ l n j x y v hx hm hn hj
  obtain ⟨T,ht,he⟩ := h v hx hm hn hj
  let d := Complex.I * ((l*j : ℝ):ℂ)
  have hd : ‖d‖ = |l*j| := by
    unfold d
    rw [norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs]
  refine ⟨d • T,?_,?_⟩
  · rw [norm_smul,hd,mul_comm |l*j|]
    refine (mul_le_mul_of_nonneg_right ht (abs_nonneg _)).trans ?_
    rw [mul_assoc,mul_assoc]
    exact mul_le_mul_of_nonneg_left (resolvent_absorb (v.pos s p) v.upper v.small.1 hn hj) hC.le
  intro F f
  have hf : (d • F : FullGraph ν) =ᵐ[Band.both ν] fun z => d * F z := Lp.coeFn_smul d F
  change _ ↔ f = d • T F
  rw [← map_smul,← he]
  exact ⟨fun h => ResolventEquation.congr h hf .rfl,fun h => h.congr hf.symm .rfl⟩

theorem high_inverse (s : Scales q R ε) (p : Profile ε ν) :
    ∃ C > 0, ∀ δ ∈ Ioc (0:ℝ) 1, ∀ κ ≥ Band.kc ν q 0 + δ, ∀ B ≥ 0, ∀ ζ : ℝ,
      ∃ T : FullGraph ν →L[ℂ] FullGraph ν, ‖T‖ ≤ gapBound C δ B κ ζ ∧
        (∀ g, ζ • T g - graphOperator s p κ B (T g) = g) ∧
        ∀ f, T (ζ • f - graphOperator s p κ B f) = f := by
  obtain ⟨C,hC,h⟩ := high_resolvent s p
  refine ⟨C,hC,?_⟩
  intro δ hδ κ hk B hB ζ
  exact complex_inverse s p (h δ hδ κ hk B hB ζ).2 (by unfold gapBound; positivity)

end GsqgSingular.Hyperplane

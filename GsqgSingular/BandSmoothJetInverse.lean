/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.BandSmoothPointwise
public import GsqgSingular.BandSmoothForced
public import GsqgSingular.HyperplaneResolvent

@[expose] public section

/-!
# Lifting an actual graph inverse to any finite order

The jet equation is imposed pointwise, including at the four endpoints.
Both existence and uniqueness use the same weighted L² operator.
-/

noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal
namespace GsqgSingular.Band
open Horizontal Horizontal.VerticalJet Hyperplane

variable {ε q R k ζ C : ℝ} {φ : ℝ → ℝ} {m : ℕ}

def JetEquation (φ : ℝ → ℝ) (q k ζ : ℝ) (g f : Jet (domain ε) m) : Prop :=
  ∀ z ∈ domain ε, Integrable (graphRow q k (value 0 f) z) (both (density φ)) ∧
    (ζ:ℂ) * value 0 f z - graphAction (density φ) q k 0 (value 0 f) z = value 0 g z

def JetInverse (ε : ℝ) (φ : ℝ → ℝ) (q k ζ : ℝ) (m : ℕ) (C : ℝ) : Prop :=
  ∀ g : Jet (domain ε) m, ∃ f : Jet (domain ε) m,
    JetEquation φ q k ζ g f ∧ ‖f‖ ≤ C*‖g‖ ∧ ∀ w, JetEquation φ q k ζ g w → w=f

theorem JetInverse.weaken {D : ℝ} (h : JetInverse ε φ q k ζ m C) (hd : C ≤ D) :
    JetInverse ε φ q k ζ m D := by
  intro g
  obtain ⟨f,hf,hb,hu⟩ := h g
  exact ⟨f,hf,hb.trans (mul_le_mul_of_nonneg_right hd (norm_nonneg _)),hu⟩

theorem jet_memLp (ν : Measure ℝ) [IsFiniteMeasure ν] (u : Jet (domain ε) m) :
    MemLp (value 0 u) 2 ν :=
  MemLp.of_bound (GraphKernel.value_measurable _ _).aestronglyMeasurable ‖u‖
    (Eventually.of_forall fun z => (value_le 0 u z).trans (norm_component_le _ _ _ _))

def lpCost (ν : Measure ℝ) [IsFiniteMeasure ν] :=
  (measureUnivNNReal ν : ℝ)^((2:ℝ≥0∞).toReal)⁻¹

theorem lpCost_nonneg (ν : Measure ℝ) [IsFiniteMeasure ν] : 0 ≤ lpCost ν := by
  unfold lpCost
  positivity

theorem jet_mass (ν : Measure ℝ) [IsFiniteMeasure ν] (u : Jet (domain ε) m) :
    ‖(jet_memLp ν u).toLp (value 0 u)‖ ≤ lpCost ν * ‖u‖ := by
  apply Lp.norm_le_of_ae_bound (norm_nonneg u)
  filter_upwards [(jet_memLp ν u).coeFn_toLp] with z hz
  rw [hz]
  exact (value_le 0 u z).trans (norm_component_le _ _ _ _)

theorem jet_equation_iff (s : Scales q R ε) (h : Bump ε φ) (g f : Jet (domain ε) m) :
    JetEquation φ q k ζ g f ↔
      ResolventEquation (density φ) q k ζ (value 0 g) (value 0 f) := by
  constructor
  · intro he
    exact h.profile.both_domain.mono he
  intro he
  exact graphAction_pointwise s h (continuousOn_rep _ _) (continuousOn_rep _ _)
    (he.mono fun _ hz => hz.2)

theorem jet_eq_of_ae (s : Scales q R ε) (h : Bump ε φ) {u v : Jet (domain ε) m}
    (he : value 0 u =ᵐ[both (density φ)] value 0 v) : u = v := by
  have he' := h.both_eq_of_ae s.pos (continuousOn_rep _ _) (continuousOn_rep _ _) he
  have hs := domain_geometry s.pos s.thin
  apply coord_zero_injective _ _ hs.1 hs.2
  apply ContinuousMap.ext
  intro z
  rw [← jet_value u z.property,← jet_value v z.property]
  exact he' z.property

theorem jet_inverse_of_shift [IsProbabilityMeasure (density φ)]
    (s : Scales q R ε) (h : Bump ε φ) (m : ℕ) :
    ∃ C > 0, ∀ k ζ K : ℝ, k ≠ 0 → 0 ≤ ζ → 0 ≤ K →
      ShiftBound (graphOperator s h.profile k 0) ζ K →
        JetInverse ε φ q k ζ m (C * (K + (ζ+|k|)⁻¹)) := by
  have hfin : IsFiniteMeasure (both (density φ)) := by unfold both; infer_instance
  obtain ⟨A,hA,ha⟩ := forced_regular s h m
  let M := lpCost (both (density φ))
  have hM : 0 ≤ M := lpCost_nonneg _
  refine ⟨A*(1+M),by positivity,?_⟩
  intro k ζ K hk hζ hK hs g
  let g₀ := (jet_memLp (both (density φ)) g).toLp (value 0 g)
  have hg : (g₀ : ℝ → ℂ) =ᵐ[both (density φ)] value 0 g := (jet_memLp _ g).coeFn_toLp
  have hgb : ‖g₀‖ ≤ M*‖g‖ := jet_mass _ _
  obtain ⟨f,hf,hb,hu⟩ := hs g₀
  have he := ((graph_shift_iff s h.profile _ _ _ _).mpr hf).congr hg.symm .rfl
  obtain ⟨v,hv,hv'⟩ := ha k ζ hk hζ f (value 0 g) ‖g‖ ⟨g,le_rfl,fun _ _ => rfl⟩ he
  refine ⟨v,(jet_equation_iff s h _ _).mpr (he.congr .rfl hv),hv'.trans ?_,?_⟩
  · have hd : 0 ≤ (ζ+|k|)⁻¹ := by positivity
    rw [div_eq_mul_inv]
    calc
      _ ≤ A * (K * (M * ‖g‖) + ‖g‖ * (ζ+|k|)⁻¹) :=
        mul_le_mul_of_nonneg_left
          (add_le_add (hb.trans (mul_le_mul_of_nonneg_left hgb hK)) le_rfl) hA.le
      _ ≤ _ := by
        have hh : 0 ≤ A * ‖g‖ * (K + M*(ζ+|k|)⁻¹) := by positivity
        linarith only [hh]
  intro w hw
  have hw' := (jet_equation_iff s h _ _).mp hw
  let w₀ := (jet_memLp (both (density φ)) w).toLp (value 0 w)
  have hw₀ : (w₀ : ℝ → ℂ) =ᵐ[both (density φ)] value 0 w :=
    (jet_memLp _ w).coeFn_toLp
  have hf₀ : w₀ = f :=
    hu w₀ ((graph_shift_iff s h.profile _ _ _ _).mp (hw'.congr hg hw₀))
  rw [hf₀] at hw₀
  exact jet_eq_of_ae s h (hw₀.symm.trans hv.symm)

end GsqgSingular.Band

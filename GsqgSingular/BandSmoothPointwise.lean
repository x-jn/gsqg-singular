/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.BandSmoothForcedEquation
public import GsqgSingular.BandSmoothConvolution
public import GsqgSingular.MonotoneBandSupport

@[expose] public section

/-!
# Pointwise equations up to the four strip endpoints

Continuity on the two intervals suffices. The values outside are
irrelevant because the signed density vanishes there. We verify
the absolute integrability of every row before applying the
full-support argument.
-/

noncomputable section
open Set MeasureTheory Filter
namespace GsqgSingular.Band
open Horizontal Horizontal.VerticalJet

variable {ε q R k B a : ℝ} {φ : ℝ → ℝ} {f g : ℝ → ℂ}

theorem Bump.both_eq_of_ae (h : Bump ε φ) (hε : 0 < ε)
    (hf : ContinuousOn f (domain ε)) (hg : ContinuousOn g (domain ε))
    (he : f =ᵐ[both (density φ)] g) : EqOn f g (domain ε) := by
  have hp : I ε ⊆ domain ε := fun _ hz => Or.inr hz
  have hn : MapsTo (fun z => -z) (I ε) (domain ε) := by
    intro z hz
    exact Or.inl ⟨by dsimp; linarith [hz.2],by dsimp; linarith [hz.1]⟩
  obtain ⟨he₁,he₂⟩ := ae_add_measure_iff.mp he
  have h₁ := h.eqOn_of_ae hε (hf.mono hp) (hg.mono hp) he₁
  have h₂ := h.eqOn_of_ae hε (hf.comp continuous_neg.continuousOn hn)
    (hg.comp continuous_neg.continuousOn hn)
    ((MeasurableEquiv.neg ℝ).measurableEmbedding.ae_map_iff.mp he₂)
  rintro z (hz|hz)
  · have hz' : -z ∈ I ε := ⟨by linarith [hz.2],by linarith [hz.1]⟩
    simpa using h₂ hz'
  exact h₁ hz

theorem jetBound_zero_order (s : Scales q R ε) (hf : ContinuousOn f (domain ε)) :
    ∃ C : ℝ, JetBound ε f 0 C := by
  have hd : ContDiffOn ℝ (0:ℕ) f (domain ε) := by
    rw [Nat.cast_zero,contDiffOn_zero]
    exact hf
  let v := ofContDiffOn _ _ (domain_geometry s.pos s.thin).2 f hd
  refine ⟨‖v‖,v,le_rfl,fun z hz => ?_⟩
  rw [jet_value _ hz]
  unfold v
  rw [coord_ofContDiffOn,Fin.val_zero,iteratedDerivWithin_zero]

theorem block_local (hq : q ∈ Ioo (0:ℝ) 1) (k : ℝ) :
    LocallyIntegrable (fun y => (Riesz.block q k y:ℂ)) := by
  rcases eq_or_ne k 0 with rfl|hk
  · have h : Riesz.block q 0 = (fun y : ℝ => base q |y|) := by
      funext y
      by_cases hy : |y| = 0 <;> simp [Riesz.block,G,hy,base]
    rw [h]
    intro z
    obtain ⟨U,hU,hi⟩ := base_local hq z
    exact ⟨U,hU,hi.ofReal⟩
  exact (Riesz.block_integrable hq hk).ofReal.locallyIntegrable

theorem Bump.row_identity (h : Bump ε φ) (hε : ε ≤ 1/10) (q k : ℝ)
    (f : ℝ → ℂ) (t z : ℝ) :
    (evenBump φ z)^2 • graphRow q k f t z =
      scalarWave φ f z * (Riesz.block q k (t-z):ℂ) := by
  rw [h.scalarWave_eq hε]
  simp only [graphRow,Riesz.block,Complex.real_smul,G,L,lossDensity,damp,sq_abs]
  ring

theorem graph_row_continuous (s : Scales q R ε) (h : Bump ε φ)
    (hf : ContinuousOn f (domain ε)) (k : ℝ) :
    (∀ t : ℝ, Integrable (graphRow q k f t) (both (density φ))) ∧
      Continuous (fun t => ∫ z, graphRow q k f t z ∂both (density φ)) := by
  obtain ⟨M,hM⟩ := jetBound_zero_order s hf
  obtain ⟨_,_,he⟩ := Smooth.scalarWave_extension s h 0
  obtain ⟨hd,hs,_⟩ := he f M hM
  have hc := HasCompactSupport.of_support_subset_isCompact (isCompact_Icc.union isCompact_Icc) hs
  have hi := block_local s.exponent k
  let L := ContinuousLinearMap.mul ℝ ℂ
  constructor
  · intro t
    rw [h.graph_integrable s.thin]
    refine (hc.convolutionExists_left L hd.continuous hi t).congr ?_
    exact Eventually.of_forall fun z => (h.row_identity s.thin q k f t z).symm
  have hid : (fun t => ∫ z, graphRow q k f t z ∂both (density φ)) =
      potential q k (scalarWave φ f) := by
    funext t
    rw [h.graph_integral s.thin]
    exact integral_congr_ae (Eventually.of_forall (h.row_identity s.thin q k f t))
  rw [hid]
  exact (hc.contDiff_convolution_left L hd hi).continuous

theorem graphAction_continuousOn (s : Scales q R ε) (h : Bump ε φ)
    (hf : ContinuousOn f (domain ε)) (k B : ℝ) :
    ContinuousOn (graphAction (density φ) q k B f) (domain ε) := by
  have hi := (graph_row_continuous s h hf k).2
  have hu := (h.shear_smooth s.exponent).continuous
  unfold graphAction
  exact continuousOn_const.mul (hi.continuousOn.sub
    ((Complex.continuous_ofReal.comp (hu.add (continuous_const.mul continuous_id))).continuousOn.mul
      hf))

theorem graphAction_pointwise (s : Scales q R ε) (h : Bump ε φ)
    (hf : ContinuousOn f (domain ε)) (hg : ContinuousOn g (domain ε)) {ζ : ℂ}
    (he : ∀ᵐ z ∂both (density φ), ζ * f z - graphAction (density φ) q k B f z = g z) :
    ∀ z ∈ domain ε, Integrable (graphRow q k f z) (both (density φ)) ∧
      ζ * f z - graphAction (density φ) q k B f z = g z := by
  have hl := ((continuousOn_const (c := ζ)).mul hf).sub (graphAction_continuousOn s h hf k B)
  have h₁ := h.both_eq_of_ae s.pos hl hg he
  exact fun z hz => ⟨(graph_row_continuous s h hf k).1 z,h₁ hz⟩

theorem GraphMode.pointwise (hm : GraphMode (density φ) q k B a f)
    (s : Scales q R ε) (h : Bump ε φ) (hf : ContinuousOn f (domain ε)) :
    ∀ z ∈ domain ε, Integrable (graphRow q k f z) (both (density φ)) ∧
      graphAction (density φ) q k B f z = ((k*a:ℝ):ℂ) * f z := by
  have h₁ := h.both_eq_of_ae s.pos (graphAction_continuousOn s h hf k B)
    (continuousOn_const.mul hf) (hm.2.2.mono fun _ hz => hz.2)
  exact fun z hz => ⟨(graph_row_continuous s h hf k).1 z,h₁ hz⟩

end GsqgSingular.Band

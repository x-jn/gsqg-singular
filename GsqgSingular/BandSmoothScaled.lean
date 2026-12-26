/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.BandSmoothMix
public import GsqgSingular.BandSmooth

@[expose] public section

/-!
# Balanced real equations for the two normalized components

The off-diagonal entries ω and t/ω are both uniformly bounded,
including at the neutral frequency. The determinant of the local
system depends on their product t.
-/

noncomputable section
open Set MeasureTheory Filter Real
open scoped ComplexConjugate InnerProductSpace ContDiff
namespace GsqgSingular.Band
open Smooth

variable {ν : Measure ℝ} {q R ε k B t wgt r : ℝ} {x y : Space ν}

def ScaledEquations (ν : Measure ℝ) (q k B wgt r : ℝ) (x y : Space ν) : Prop :=
  (∀ z, weak ν q k B 0 y z = wgt * ⟪x,z⟫_ℝ) ∧
  (∀ z, weak ν q k B 2 x z = -r * ⟪y,z⟫_ℝ)

theorem Normalized.rescale [IsProbabilityMeasure ν] (hn : Normalized ν q k B t x y)
    (s : Scales q R ε) (p : Profile ε ν) (hwgt : 0 < wgt) :
    ScaledEquations ν q k B wgt (t/wgt) ((√wgt)⁻¹ • x) (√wgt • y) := by
  obtain ⟨K,hK,hK'⟩ := form_bilinear s p k B 0
  obtain ⟨D,hD,hD'⟩ := form_bilinear s p k B 2
  have hw := sqrt_pos.mpr hwgt
  constructor
  · intro z
    rw [weak_eq hK hK',Hilbert.smul_left,← weak_eq hK hK',hn.response _,real_inner_smul_left]
    field_simp
    rw [sq_sqrt hwgt.le,mul_comm]
  intro z
  rw [weak_eq hD hD',Hilbert.smul_left,← weak_eq hD hD',hn.eqn,real_inner_smul_left]
  field_simp
  rw [sq_sqrt hwgt.le]
  ring

theorem ScaledEquations.direct [IsProbabilityMeasure ν]
    (he : ScaledEquations ν q k B wgt r x y) (s : Scales q R ε) (p : Profile ε ν) :
    ∀ᵐ z ∂both ν, (∫ w, graphRow q k (parity x y) z w ∂both ν) =
      mixing (U ν q z + B*z) wgt r (parity x y z) := by
  have h : ∀ᵐ z ∂ν, (∫ w, graphRow q k (parity x y) z w ∂both ν) =
      mixing (U ν q z + B*z) wgt r (parity x y z) := by
    filter_upwards [p.strip,action_of_weak s p he.1,action_of_weak s p he.2,
      action_split s p (Lp.memLp y) k B 0,action_split s p (Lp.memLp x) k B 2]
      with z hz hy hx hy' hx'
    obtain ⟨_,hi⟩ := graphRow_integral s p hz hx'.1 hy'.1
    have hu := hx'.2.symm.trans hx
    have hv := hy'.2.symm.trans hy
    rw [hi,parity_pos x y (by linarith [(s.point hz).1]),
      show T ν q k 2 x z = (U ν q z+B*z)*x z + r*y z by linarith,
      show T ν q k 0 y z = (U ν q z+B*z)*y z - wgt*x z by linarith]
    simp [mixing]
  refine ae_add_measure_iff.mpr ⟨h,(MeasurableEquiv.neg ℝ).measurableEmbedding.ae_map_iff.mpr ?_⟩
  filter_upwards [h] with z hz
  change (∫ w, graphRow q k (parity x y) (-z) w ∂both ν) =
    mixing (U ν q (-z) + B*(-z)) wgt r (parity x y (-z))
  rw [U_odd,mul_neg,← neg_add,parity_neg,mixing_reflect,← hz,← integral_conj,
    ← both_reflect ν,integral_map_equiv,both_reflect ν]
  exact integral_congr_ae (Eventually.of_forall fun w => graphRow_neg q k x y z w)

variable {φ : ℝ → ℝ}

theorem Bump.scalar_coupled (h : Bump ε φ) (hε : ε ≤ 1/10)
    {P : Type*} {a b : P → ℝ → ℂ} {p : P} {f : ℝ → ℂ}
    (he : f =ᵐ[both (density φ)] coupled a b p q k (scalarWave φ f)) :
    scalarWave φ f =ᵐ[volume] coupled (fun w => scalarWave φ (a w))
      (fun w => scalarWave φ (b w)) p q k (scalarWave φ f) := by
  filter_upwards [(h.graph_ae hε).mp he] with z hz
  by_cases ht : evenBump φ z = 0
  · simp [coupled,scalarWave,(h.b_sign hε z).deriv,ht]
  change ((-deriv (Band.b φ) z:ℝ) • f z) = _
  rw [hz ht]
  simp [scalarWave,coupled,Complex.real_smul,mul_assoc]

def parameters (B wgt t : ℝ) : Parameters := ((B,√t),(wgt,t/wgt))

theorem ScaledEquations.fixed {x y : Space (density φ)}
    (he : ScaledEquations (density φ) q k B wgt (t/wgt) x y)
    (s : Scales q R ε) (h : Bump ε φ) (hk : 0 < k) (hB : 0 ≤ B)
    (ht : 0 ≤ t) (hwgt : 0 < wgt) :
    parity x y =ᵐ[both (density φ)] coupled (Smooth.direct s φ) (Smooth.reverse s φ)
      (parameters B wgt t) q k (scalarWave φ (parity x y)) := by
  have hp := h.probability
  have ha : (√t)^2 = wgt*(t/wgt) := by rw [sq_sqrt ht,mul_div_cancel₀ _ hwgt.ne']
  filter_upwards [he.direct s h.profile,h.profile.both_domain] with z hz hz'
  rw [h.graph_potential s.thin q hk] at hz
  rw [coupled,hz]
  exact (coupling_inverse s h hB ha hz' _).symm

end GsqgSingular.Band

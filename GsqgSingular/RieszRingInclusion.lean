/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.RieszRingOperator
public import GsqgSingular.HyperplaneResolventBasic

@[expose] public section

/-!
# The invariant graph inclusion in the vertical scalar space
-/

noncomputable section
open Set MeasureTheory Real Filter
namespace GsqgSingular.Riesz
open Band (Bump density evenBump both)
open GraphLevel (signedDensity)
open Hyperplane (FullGraph)

variable {L ε : ℝ} {φ : ℝ → ℝ} {f g : ℝ → ℂ}

theorem active_mem (hL : 10 < L) (he : ε ≤ 1/10) (p : Bump ε φ)
    {z : ℝ} (hz : evenBump φ z ≠ 0) : z ∈ segment L := by
  have ht := (abs_lt.mp ((p.even_active he z).mp hz)).2
  exact abs_le.mp (by linarith : |z| ≤ L/2)

theorem active_signed (he : ε ≤ 1/10) (p : Bump ε φ)
    {z : ℝ} (hz : evenBump φ z ≠ 0) : signedDensity φ z ≠ 0 := by
  have ht : z ≠ 0 := by
    rintro rfl
    exact hz (by simp [evenBump,p.left_zero he le_rfl])
  rw [GraphLevel.signedDensity_eq p he]
  exact mul_ne_zero (by rcases Real.sign_apply_eq_of_ne_zero z ht with h|h <;>
    simp [h]) (pow_ne_zero _ hz)

theorem ring_graph_ae (hL : 10 < L) (he : ε ≤ 1/10) (p : Bump ε φ)
    {P : ℝ → Prop} (h : ∀ᵐ z ∂ringMeasure L, P z) :
    ∀ᵐ z ∂both (density φ), P z := by
  rw [p.graph_ae he]
  filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp h] with z hz h₀
  exact hz (active_mem hL he p h₀)

theorem graph_ring_ae (he : ε ≤ 1/10) (p : Bump ε φ) (L : ℝ)
    {P : ℝ → Prop} (h : ∀ᵐ z ∂both (density φ), P z) :
    ∀ᵐ z ∂ringMeasure L, signedDensity φ z ≠ 0 → P z := by
  apply ae_restrict_of_ae
  filter_upwards [(p.graph_ae he).mp h] with z hz hs
  exact hz (fun hh => hs (by rw [GraphLevel.signedDensity_eq p he,hh,sq,zero_mul,mul_zero]))

theorem ring_graph_lp (hL : 10 < L) (he : ε ≤ 1/10) (p : Bump ε φ)
    (hf : MemLp f 2 (ringMeasure L)) : MemLp f 2 (both (density φ)) := by
  obtain ⟨M,hM⟩ := (show IsCompact (segment L) from isCompact_Icc).exists_bound_of_continuousOn
    (p.even_smooth.continuous.pow 2).continuousOn
  apply hf.of_measure_le_smul (show ENNReal.ofReal M ≠ ⊤ by finiteness)
  rw [p.both_density he,density,ringMeasure,← withDensity_const,← withDensity_indicator
    (measurableSet_Icc (a:=-(L/2)) (b:=L/2))]
  refine withDensity_mono (Eventually.of_forall fun z => ?_)
  by_cases hz : z ∈ segment L
  · rw [Set.indicator_of_mem hz]
    exact ENNReal.ofReal_le_ofReal ((Real.le_norm_self _).trans (hM z hz))
  have hh : evenBump φ z = 0 := by_contra fun h => hz (active_mem hL he p h)
  dsimp only
  rw [hh,sq,zero_mul,ENNReal.ofReal_zero]
  exact zero_le

def Inclusion (φ : ℝ → ℝ) (L : ℝ)
    (J : FullGraph (density φ) →ₗ[ℂ] RingSpace L) : Prop :=
  ∀ f : FullGraph (density φ), (J f : ℝ → ℂ) =ᵐ[ringMeasure L] graphProduct φ f

theorem inclusion_exists (he : ε ≤ 1/10) (p : Bump ε φ) (L : ℝ) :
    ∃ J : FullGraph (density φ) →ₗ[ℂ] RingSpace L, Inclusion φ L J := by
  have hi (f : FullGraph (density φ)) : MemLp (graphProduct φ f) 2 (ringMeasure L) := by
    rw [← scalarWave_eq p]
    exact (p.scalarWave_memLp he (Lp.memLp f)).restrict _
  let J := fun f => (hi f).toLp (graphProduct φ f)
  have hj (f : FullGraph (density φ)) :
      (J f : ℝ → ℂ) =ᵐ[ringMeasure L] graphProduct φ f := (hi f).coeFn_toLp
  let T : FullGraph (density φ) →ₗ[ℂ] RingSpace L := {
    toFun := J
    map_add' := by
      intro f g
      apply Lp.ext
      filter_upwards [hj (f+g),Lp.coeFn_add (J f) (J g),hj f,hj g,
        graph_ring_ae he p L (Lp.coeFn_add f g)] with z h₁ h₂ h₃ h₄ h₅
      rw [h₁,h₂,Pi.add_apply,h₃,h₄,graphProduct,graphProduct,graphProduct]
      by_cases h : signedDensity φ z = 0
      · simp [h]
      rw [h₅ h,Pi.add_apply,mul_add]
    map_smul' := by
      intro c f
      rw [RingHom.id_apply]
      apply Lp.ext
      filter_upwards [hj (c • f),Lp.coeFn_smul c (J f),hj f,
        graph_ring_ae he p L (Lp.coeFn_smul c f)] with z h₁ h₂ h₃ h₄
      rw [h₁,h₂,Pi.smul_apply,h₃,graphProduct,graphProduct]
      by_cases h : signedDensity φ z = 0
      · simp [h]
      rw [h₄ h,Pi.smul_apply,smul_eq_mul,smul_eq_mul,mul_left_comm] }
  exact ⟨T,hj⟩

variable {J : FullGraph (density φ) →ₗ[ℂ] RingSpace L}

theorem Inclusion.injective (h : Inclusion φ L J) (hL : 10 < L)
    (he : ε ≤ 1/10) (p : Bump ε φ) : Function.Injective J := by
  intro f g hg
  apply Lp.ext
  have hh := h f
  rw [hg] at hh
  have hp : ∀ᵐ z ∂both (density φ), signedDensity φ z ≠ 0 :=
    (p.graph_ae he).mpr (Eventually.of_forall fun _ => active_signed he p)
  filter_upwards [hp,ring_graph_ae hL he p (hh.symm.trans (h g))] with z hz h₁
  exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hz) h₁

theorem Inclusion.image (h : Inclusion φ L J) (hL : 10 < L)
    (he : ε ≤ 1/10) (p : Bump ε φ) (hf : MemLp f 2 (ringMeasure L)) :
    ∃ y, (J y : ℝ → ℂ) =ᵐ[ringMeasure L] graphProduct φ f := by
  let g := (ring_graph_lp hL he p hf).toLp f
  have hg : (g : ℝ → ℂ) =ᵐ[both (density φ)] f := (ring_graph_lp hL he p hf).coeFn_toLp
  refine ⟨g,(h g).trans ?_⟩
  filter_upwards [graph_ring_ae he p L hg] with z hz
  by_cases h₀ : signedDensity φ z = 0
  · simp [graphProduct,h₀]
  rw [graphProduct,graphProduct,hz h₀]

end GsqgSingular.Riesz

/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.SlowGraphVariationProduct

@[expose] public section

/-!
# Continuous dependence of the moving time integral

On a single coefficient the integration operator does not depend on the
frame. The multiplier containing the instantaneous frequency is applied
first. This also applies to the lattice's zero mode.
-/

noncomputable section
set_option synthInstance.maxHeartbeats 160000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 900000
open Set
open scoped ENNReal
namespace GsqgSingular.SlowGraph.Parameter
open Causal Horizontal Horizontal.Capped Horizontal.VerticalJet

variable {Z : Type*} [TopologicalSpace Z] {T ε : ℝ} {G : Grid} {m : ℕ}
    {C : Z → Clock T} {u : ∀ z, (C z).Paths G (domain ε) m}

def primitive (D : Clock T) (E : Set ℝ) [CompactSpace E] (m : ℕ) :
    C(Time T, Jet E m) →L[ℂ] C(Time T, Jet E m) :=
  (D.accumulate 1).mkContinuous T (fun v => by
    refine (ContinuousMap.norm_le _ (mul_nonneg D.time.le (norm_nonneg _))).mpr fun t => ?_
    rw [Clock.accumulate_eq]
    simp only [one_apply,one_smul]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const
      (fun x _ => v.norm_coe_le_norm (D.clip x))).trans ?_
    rw [sub_zero,abs_of_nonneg t.property.1,mul_comm]
    exact mul_le_mul_of_nonneg_right t.property.2 (norm_nonneg _))

theorem varies_integral {E : Set ℝ} [CompactSpace E] {v : Z → C(Time T, Jet E m)}
    {σ : Z → C(Time T, ℂ)} (hs : Continuous σ) (hv : Continuous v) :
    Continuous fun z => (C z).accumulate (σ z) (v z) := by
  by_cases hz : Nonempty Z
  · let D := C (Classical.choice hz)
    have h : Continuous (fun z => timeSymbol (σ z) E m (v z)) := by
      apply ContinuousMap.continuous_of_continuous_uncurry
      exact ((hs.comp continuous_fst).eval continuous_snd).smul
        ((hv.comp continuous_fst).eval continuous_snd)
    refine ((primitive D E m).continuous.comp h).congr fun z => ContinuousMap.ext fun t => ?_
    change D.accumulate 1 (timeSymbol (σ z) E m (v z)) t = _
    rw [Clock.accumulate_eq,Clock.accumulate_eq]
    simp only [one_apply,one_smul,timeSymbol_apply]
    rfl
  · exact continuous_iff_continuousAt.mpr fun z => (hz ⟨z⟩).elim

theorem Varies.primitive (h : Varies u) :
    Varies (fun z => (C z).primitive G (domain ε) m (u z)) := by
  intro j
  simp only [Clock.primitive_coeff]
  exact varies_integral continuous_const (h j)

theorem Varies.duhamel (h : Varies u) (hc : Continuous fun z => (C z).scale) :
    Varies (fun z => (C z).duhamel G (domain ε) m (u z)) := by
  intro j
  simp only [Clock.duhamel_coeff]
  have hs : Continuous (fun z => (C z).multiplier (G.freq j)) := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact continuous_const.mul (Complex.continuous_ofReal.comp
      (((hc.comp continuous_fst).eval continuous_snd).mul continuous_const))
  exact varies_integral hs (h j)

theorem varies_complexify {ν : Z → Scalar T} (hν : Continuous ν) :
    Continuous (fun z => Clock.complexify (ν z)) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact Complex.continuous_ofReal.comp ((hν.comp continuous_fst).eval continuous_snd)

end GsqgSingular.SlowGraph.Parameter

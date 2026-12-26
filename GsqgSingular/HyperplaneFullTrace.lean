module

public import GsqgSingular.HyperplaneFullPath
public import GsqgSingular.HyperplaneNormalGraph

@[expose] public section

/-!
# The initial graph of a selected two-window solution

The homogeneous backward graph used below is independent of the
forcing. All dependence of the initial value on the forcing lies
in one complex scalar. This scalar need never be divided by the
size of the forcing, including at a vanishing frequency coefficient.
-/

noncomputable section
namespace GsqgSingular.Hyperplane

open MeasureTheory Set Filter GsqgSingular.Propagator
open Band (Scales Profile)

variable {ν : Measure ℝ} [IsProbabilityMeasure ν]
variable {q R ε a e t δ L μ l k η r₀ : ℝ}
variable {w : Schedule a t δ} {P : Graph ν →L[ℝ] Graph ν} {Y : Graph ν}
variable {N : ℝ → FullGraph ν}

namespace Window

variable (v : Window ν q R L μ l k η r₀ e w P Y)
variable (s : Scales q R ε) (p : Profile ε ν)

def normalPath : ℝ → FullGraph ν :=
  (w.restrict le_rfl v.ending_mem.2).normalGraph s p v.freq.1.le Y

theorem normalPath_solves :
    (w.restrict le_rfl v.ending_mem.2).GraphSolution q k 0 v.ending
      (graphMap s p Y) (v.normalPath s p) :=
  Schedule.normalGraph_solves _ s p v.freq.1.le v.ending_mem.1 Y

theorem normalPath_nonzero {r : ℝ} (hr : r ∈ Icc a v.ending) :
    v.normalPath s p r ≠ 0 :=
  Schedule.normalGraph_nonzero _ s p v.freq.1.le v.choice.nonzero hr

theorem normalPath_bound {M : ℝ} (hB : (w.evolution s p v.freq.1.le).Bounds M)
    {r : ℝ} (hr : r ∈ Icc a v.ending) :
    ‖v.normalPath s p r‖ ≤ Real.sqrt (factor (δ/2) M) * ‖v.normalPath s p a‖ :=
  (w.restrict le_rfl v.ending_mem.2).normalGraph_bound s p v.freq.1.le
    (hB.restrict le_rfl v.ending_mem.2) (v.ending_plane s p) hr

theorem path_initial {F : ℝ → Graph ν} (hF : IntervalIntegrable F volume a t) :
    ∃ c : ℝ, v.path s p hF a = c • (pairRotation _).op
      (((w.evolution s p v.freq.1.le).restrict le_rfl v.ending_mem.2).auxiliary Y a) := by
  let S := w.evolution s p v.freq.1.le
  have hu := v.ending_mem
  have hi := hF.mono_set (uIcc_subset_uIcc_left (Icc_subset_uIcc hu))
  obtain ⟨c,hc⟩ := (S.restrict le_rfl hu.2).selected_line hu.1 Y 0 hi
  exact ⟨c,(S.pathTo_selected hF hu Y 0 hi (left_mem_Icc.mpr hu.1)).trans hc⟩

theorem fullPath_initial (hN : IntervalIntegrable N volume a t) :
    ∃ c : ℂ, v.fullPath s p hN a = c • graphFlat s p (v.normalPath s p a) := by
  have hat := v.join.1.trans v.join.2
  have hF := w.asEnergy_integrable s p hat k hN
  obtain ⟨h₁,h₂⟩ := v.pathDouble_parts s p hF (left_mem_Icc.mpr hat)
  obtain ⟨_,hc⟩ := v.path_initial s p (integrable_map_time copy₁ hF)
  obtain ⟨_,hd⟩ := v.path_initial s p (integrable_map_time copy₂ hF)
  exact double_normal_line s p (h₁.trans hc) (h₂.trans hd)

end Window

/-- The quantitative part of ev:trace at full graph level, with
the selected normal evolved only up to its prescribed endpoint. -/
theorem trace_full (s : Scales q R ε) (p : Profile ε ν) (n : ℕ) :
    ∀ᶠ L : ℝ in atTop, let Q := scaleQ L
      ∀ {a e t l k r₀ : ℝ} {w : Schedule a t ((Q ^ 3)⁻¹)}
        {P : Graph ν →L[ℝ] Graph ν} {Y : Graph ν} {N : ℝ → FullGraph ν}
        (v : Window ν q R L (scaleMu L) l k (Real.sqrt Q)⁻¹ r₀ e w P Y),
        t - a ≤ Q ^ 2 → (∀ r ∈ Icc a t, w.lam r + w.shear r ≤ Q ^ n) →
        ∀ hN : IntervalIntegrable N volume a t,
        ∃ c : ℂ, v.fullPath s p hN a = c • graphFlat s p (v.normalPath s p a) ∧
          ∀ r ∈ Icc a v.ending,
            ‖c‖ * ‖v.normalPath s p r‖ ≤ Q ^ (30*n+200) * ‖v.fullPath s p hN a‖ := by
  filter_upwards [junction_losses s p n] with L hu
  intro Q a e t l k r₀ w P Y N v hlen hw hN
  obtain ⟨M,hM,_,hJ⟩ := hu w v.freq.1.le v.freq.2 v.join hlen hw
  have hb := startFactor_nonneg hM.pos M
  have hle := le_mul_of_one_le_right (Real.sqrt_nonneg (factor ((Q ^ 3)⁻¹ / 2) M))
    (le_add_of_nonneg_left hb : 1 ≤ startFactor ((Q ^ 3)⁻¹ / 2) M + 1)
  have hq := hle.trans ((le_add_of_nonneg_left hb).trans hJ)
  obtain ⟨c,hc⟩ := v.fullPath_initial s p hN
  refine ⟨c,hc,?_⟩
  intro r hr
  rw [hc,norm_smul,graphFlat_norm,mul_left_comm (Q ^ _)]
  exact mul_le_mul_of_nonneg_left ((v.normalPath_bound s p hM hr).trans
    (mul_le_mul_of_nonneg_right hq (norm_nonneg _))) (norm_nonneg c)

end GsqgSingular.Hyperplane

/- Jianuo Xu, 2026. CC BY 4.0. The time integral construction adapts
   Gsqg/FlowIntegral.lean, x-jn/gsqg-blowup, commit
   5315524442723829cee65b04dccfa85617ac1f0a. -/
module

public import GsqgSingular.GraphLevelResponseEquation

@[expose] public section

/-!
# From the Fourier evolution to the graph evolution

The integrated time equation is a bounded linear identity on coefficient
paths. This permits synthesis without any differentiability assumption
on the frequency integrals, also at the two endpoints.
-/

noncomputable section
open Set MeasureTheory
namespace GsqgSingular.GraphLevel.ErrorMode.Time
open Horizontal Horizontal.VerticalJet Horizontal.Weights Horizontal.StarProduct
open Horizontal.KernelData (Strip)

variable {S ε : ℝ} {m n : ℕ} {μ : Measure ℝ}

set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 900000

abbrev J (S : ℝ) := Icc (0:ℝ) S
abbrev Curves (S ε : ℝ) (m : ℕ) := C(J S, Jet (domain ε) m)

def read (h : 0 ≤ S) (y : domain ε) (f : Curves S ε m) (s : ℝ) :=
  coordCLM (domain ε) m 0 y (f (projIcc 0 S h s))

theorem read_continuous (h : 0 ≤ S) (y : domain ε) (f : Curves S ε m) :
    Continuous (read h y f) :=
  (coordCLM (domain ε) m 0 y).continuous.comp (f.continuous.comp continuous_projIcc)

theorem read_mem (h : 0 ≤ S) (y : domain ε) (f : Curves S ε m) (t : J S) :
    read h y f t = coord (domain ε) m 0 (f t) y := by
  rw [read,projIcc_of_mem h t.property]
  rfl

def accumulated (h : 0 ≤ S) (t : J S) (y : domain ε) : Curves S ε m →ₗ[ℂ] ℂ where
  toFun f := ∫ r in (0:ℝ)..t.val, read h y f r
  map_add' f g := by
    simp only [read,add_apply,map_add]
    exact intervalIntegral.integral_add
      ((read_continuous h y f).intervalIntegrable _ _)
      ((read_continuous h y g).intervalIntegrable _ _)
  map_smul' c f := by
    simp only [read,smul_apply,map_smul,RingHom.id_apply]
    exact intervalIntegral.integral_smul c (read h y f)

def integralCLM (m : ℕ) (h : 0 ≤ S) (t : J S) (y : domain ε) : Curves S ε m →L[ℂ] ℂ :=
  (accumulated h t y).mkContinuous S fun f => by
    change ‖∫ r in (0:ℝ)..t.val, read h y f r‖ ≤ _
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := ‖f‖) ?_).trans ?_
    · intro r _
      exact (norm_coordCLM_le (domain ε) m 0 y _).trans (f.norm_coe_le_norm _)
    · rw [sub_zero,abs_of_nonneg t.property.1,mul_comm]
      exact mul_le_mul_of_nonneg_right t.property.2 (norm_nonneg _)

def changeCLM (m : ℕ) (h : 0 ≤ S) (t : J S) (y : domain ε) : Curves S ε m →L[ℂ] ℂ :=
  (coordCLM (domain ε) m 0 y).comp
    (ContinuousMap.evalCLM ℂ t - ContinuousMap.evalCLM ℂ (⟨0,left_mem_Icc.mpr h⟩ : J S))

theorem change_eq (h : 0 ≤ S) (t : J S) (y : domain ε) (f : Curves S ε m) :
    changeCLM m h t y f = read h y f t - read h y f 0 := by
  change coordCLM (domain ε) m 0 y (f t - f ⟨0,left_mem_Icc.mpr h⟩) = _
  rw [map_sub,read_mem,read,projIcc_of_mem h (left_mem_Icc.mpr h)]
  rfl

/-- The relation is on the zeroth vertical component, simultaneously at
all labels. It imposes no time derivative on the highest jet. -/
def Derivative (h : 0 ≤ S) (f : Curves S ε m) (g : Curves S ε n) : Prop :=
  ∀ (t : J S) (y : domain ε),
    HasDerivWithinAt (read h y f) (read h y g t) (J S) t

theorem derivative_iff (h : 0 ≤ S) (f : Curves S ε m) (g : Curves S ε n) :
    Derivative h f g ↔ ∀ (t : J S) (y : domain ε),
      changeCLM m h t y f = integralCLM n h t y g := by
  constructor
  · intro hd t y
    rw [change_eq]
    change _ = ∫ r in (0:ℝ)..t.val, read h y g r
    refine (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le t.property.1
      ((read_continuous h y f).continuousOn) ?_
      ((read_continuous h y g).intervalIntegrable _ _)).symm
    intro r hr
    have hh : r ∈ Ioo (0:ℝ) S := ⟨hr.1,hr.2.trans_le t.property.2⟩
    exact (hd ⟨r,Ioo_subset_Icc_self hh⟩ y).hasDerivAt (Icc_mem_nhds hh.1 hh.2)
  · intro he t y
    have hc := read_continuous h y g
    have hd := intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t.val)
      (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
    refine (hd.add_const (read h y f 0)).hasDerivWithinAt.congr_of_mem
      (fun r hr => ?_) t.property
    have ht := he ⟨r,hr⟩ y
    rw [change_eq] at ht
    exact sub_eq_iff_eq_add.mp ht

theorem synth_derivative (h : 0 ≤ S)
    {f : ℝ → Curves S ε m} {g : ℝ → Curves S ε n}
    (hf : Integrable f μ) (hg : Integrable g μ)
    (hd : ∀ᵐ k ∂μ, Derivative h (f k) (g k)) (x : ℝ) :
    Derivative h (synth μ f x) (synth μ g x) := by
  rw [derivative_iff]
  intro t y
  let M : Curves S ε m →L[ℂ] ℂ := changeCLM m h t y
  let N : Curves S ε n →L[ℂ] ℂ := integralCLM n h t y
  have he : (fun k => M (f k)) =ᵐ[μ] (fun k => N (g k)) :=
    hd.mono fun k hk => (derivative_iff h (f k) (g k)).mp hk t y
  have h₁ := synth_map (E := Curves S ε m) (F := ℂ) M hf x
  have h₂ := synth_map (E := Curves S ε n) (F := ℂ) N hg x
  exact h₁.symm.trans ((synth_congr he x).trans h₂)

variable {W : Weights (J S)} {Z : Event → ℝ}

theorem read_graph (h : 0 ≤ S) {u : Strip W μ ε m}
    (hrep : ∀ t : J S, GraphKernel.Represents μ (atTime u t) (GraphLevel.slice Z t))
    (x : ℝ) (y : domain ε) (t : J S) :
    read h y (synth μ (coeff u) x) t = (Z ((t,x),y) : ℂ) := by
  have hr := hrep t (x,y) y.property
  rw [read_mem,← synth_atTime]
  simp only [value,Compactness.rep_of_mem _ y.property,component_eq _ _ (Nat.zero_le m)] at hr
  exact hr

end GsqgSingular.GraphLevel.ErrorMode.Time

namespace GsqgSingular.GraphLevel.ErrorMode.Family.TorusResponse
open Horizontal Horizontal.VerticalJet Horizontal.Weights Horizontal.StarProduct
open Horizontal.KernelData (Strip)

variable {S ε : ℝ} {m n : ℕ} {μ : Measure ℝ} {W : Weights (Time.J S)}
    {D : Family ε m} {Z : Event → ℝ} (R : D.TorusResponse W μ)

set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 950000

def FrequencyEquation (h : 0 ≤ S) (hn : n+1 ≤ m) (u : Strip W μ ε m) : Prop :=
  ∀ᵐ k ∂μ, Time.Derivative h (coeff u k) (coeff (R.transport hn u) k)

theorem evolution_of_frequency {h : 0 ≤ S} {hn : n+1 ≤ m} {u : Strip W μ ε m}
    (hrep : ∀ t, GraphKernel.Represents μ (atTime u t) (GraphLevel.slice Z t))
    (heq : R.FrequencyEquation h hn u) (t : Time.J S) :
    R.Evolution hn u Z (Time.J S) t t := by
  intro x y
  have hd := Time.synth_derivative h (finite_coeff u).integrable
    (finite_coeff (R.transport hn u)).integrable heq x t y
  rw [Time.read_mem h y _ t] at hd
  refine (Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt _ hd).congr_of_mem ?_ t.property
  intro r hr
  exact (congrArg Complex.re (Time.read_graph h hrep x y ⟨r,hr⟩)).symm

end GsqgSingular.GraphLevel.ErrorMode.Family.TorusResponse

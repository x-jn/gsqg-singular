module

public import GsqgSingular.PropagatorCoefficient
public import GsqgSingular.PropagatorTrace

@[expose] public section

/-! # Dependence on the exterior coefficients in ev:cont

The two scalar paths are the constant left extensions to a common
horizon, while the input G is the source before multiplication by λ k.
For a graph space E one uses the real representation of i N for G.
The map from (κ,B) to its generator is continuous in operator norm.
-/

noncomputable section
namespace GsqgSingular.Propagator

open Set Filter MeasureTheory
open scoped Topology

structure Exterior (a b : ℝ) where
  lam : ℝ → ℝ
  shear : ℝ → ℝ
  k : ℝ
  cont_lam : ContinuousOn lam (Icc a b)
  cont_shear : ContinuousOn shear (Icc a b)
  nonneg : ∀ r ∈ Icc a b, 0 ≤ lam r * k

namespace Exterior

variable {a b : ℝ} {I : Type*} {l : Filter I}
    {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (w : Exterior a b) {w' : I → Exterior a b} {B : ℝ × ℝ → E →L[ℝ] E}
    {G : ℝ → E} {G' : I → ℝ → E}

def parameters (t : ℝ) := (w.lam t * w.k,w.shear t)

theorem continuousOn_parameters : ContinuousOn w.parameters (Icc a b) :=
  (w.cont_lam.mul continuousOn_const).prodMk w.cont_shear

def operator (B : ℝ × ℝ → E →L[ℝ] E) (t : ℝ) := B (w.parameters t)

theorem continuousOn_operator (hB : ContinuousOn B {z | 0 ≤ z.1}) :
    ContinuousOn (w.operator B) (Icc a b) :=
  hB.comp w.continuousOn_parameters w.nonneg

def source (G : ℝ → E) (t : ℝ) := (w.lam t * w.k) • G t

theorem source_integrable (hab : a ≤ b) (hG : IntervalIntegrable G volume a b) :
    IntervalIntegrable (w.source G) volume a b :=
  hG.continuousOn_smul (by rw [uIcc_of_le hab]; exact w.cont_lam.mul continuousOn_const)

structure Converges (w : Exterior a b) (w' : I → Exterior a b) (l : Filter I) : Prop where
  lam : TendstoUniformlyOn (fun i => (w' i).lam) w.lam l (Icc a b)
  shear : TendstoUniformlyOn (fun i => (w' i).shear) w.shear l (Icc a b)
  frequency : Tendsto (fun i => (w' i).k) l (𝓝 w.k)

variable {w}

theorem Converges.parameters (h : Converges w w' l) :
    TendstoUniformlyOn (fun i => (w' i).parameters) w.parameters l (Icc a b) :=
  uniform_pair (uniform_harmonic w.cont_lam (fun i => (w' i).cont_lam) h.lam h.frequency)
    h.shear

theorem Converges.operator (h : Converges w w' l) (hB : ContinuousOn B {z | 0 ≤ z.1}) :
    TendstoUniformlyOn (fun i => (w' i).operator B) (w.operator B) l (Icc a b) :=
  uniform_band hB w.continuousOn_parameters (fun i => (w' i).continuousOn_parameters)
    w.nonneg (fun i => (w' i).nonneg) h.parameters

theorem Converges.generator_integral (h : Converges w w' l) (hab : a ≤ b)
    (hB : ContinuousOn B {z | 0 ≤ z.1}) :
    Tendsto (fun i => ∫ r in a..b, ‖w.operator B r - (w' i).operator B r‖) l (𝓝 0) :=
  integral_tendsto_of_uniform hab (w.continuousOn_operator hB)
    (fun i => (w' i).continuousOn_operator hB) (h.operator hB)

theorem Converges.source_integral (h : Converges w w' l) (hab : a ≤ b)
    (hG : IntervalIntegrable G volume a b) (hG' : ∀ i, IntervalIntegrable (G' i) volume a b)
    (hg : Tendsto (fun i => ∫ r in a..b, ‖G r - G' i r‖) l (𝓝 0)) :
    Tendsto (fun i => ∫ r in a..b, ‖w.source G r - (w' i).source (G' i) r‖) l (𝓝 0) :=
  scaled_integral_tendsto hab (w.cont_lam.mul continuousOn_const)
    (fun i => (w' i).cont_lam.mul continuousOn_const) hG hG'
    (uniform_harmonic w.cont_lam (fun i => (w' i).cont_lam) h.lam h.frequency) hg

variable [CompleteSpace E] {s t z : ℝ} {s' t' z' : I → ℝ} {y : E} {y' : I → E}

/-- The unconstrained branch, extended to the left at the moving
initial time, including the zero-data high branch. -/
theorem Converges.initial_value (h : Converges w w' l)
    (hB : ContinuousOn B {z | 0 ≤ z.1})
    (hG : IntervalIntegrable G volume a b) (hG' : ∀ i, IntervalIntegrable (G' i) volume a b)
    (hs : s ∈ Icc a b) (hs' : ∀ i, s' i ∈ Icc a b)
    (hg : Tendsto (fun i => ∫ r in a..b, ‖G r - G' i r‖) l (𝓝 0))
    (hu : Tendsto s' l (𝓝 s)) (hy : Tendsto y' l (𝓝 y)) :
    TendstoUniformlyOn (fun i => moving ((w' i).continuousOn_operator hB)
      ((w' i).source_integrable ((hs' i).1.trans (hs' i).2) (hG' i)) (hs' i) (s' i) (y' i))
      (moving (w.continuousOn_operator hB) (w.source_integrable (hs.1.trans hs.2) hG)
        hs s y) l (Icc a b) := by
  have hab := hs.1.trans hs.2
  exact moving_tendstoUniformlyOn (w.continuousOn_operator hB) (w.source_integrable hab hG)
    (fun i => (w' i).continuousOn_operator hB) (fun i => (w' i).source_integrable hab (hG' i))
    hs hs' (left_mem_Icc.mpr hs.2) (fun i => left_mem_Icc.mpr (hs' i).2)
    (h.generator_integral hab hB) (h.source_integral hab hG hG' hg) hu hu hy

/-- The constrained branch of ev:cont in the graph norm, with the
exterior coefficients and unscaled sources as input data. -/
theorem Converges.trace (h : Converges w w' l)
    (ι : E →L[ℝ] H) (R : E →L[ℝ] E) (J : H →L[ℝ] H)
    (hB : ContinuousOn B {z | 0 ≤ z.1})
    (hG : IntervalIntegrable G volume a b) (hG' : ∀ i, IntervalIntegrable (G' i) volume a b)
    (hs : s ∈ Icc a b) (hs' : ∀ i, s' i ∈ Icc a b)
    (ht : t ∈ Icc a b) (ht' : ∀ i, t' i ∈ Icc a b)
    (hne : ι (flow (w.continuousOn_operator hB) t s y) ≠ 0)
    (hg : Tendsto (fun i => ∫ r in a..b, ‖G r - G' i r‖) l (𝓝 0))
    (hu : Tendsto s' l (𝓝 s)) (hv : Tendsto t' l (𝓝 t))
    (hy : Tendsto y' l (𝓝 y)) (hz : Tendsto z' l (𝓝 z)) :
    TendstoUniformlyOn (fun i => tracePath ((w' i).continuousOn_operator hB)
      ((w' i).source_integrable ((hs' i).1.trans (hs' i).2) (hG' i))
      ι R J (s' i) (t' i) (y' i) (z' i))
      (tracePath (w.continuousOn_operator hB) (w.source_integrable (hs.1.trans hs.2) hG)
        ι R J s t y z) l (Icc a b) := by
  have hab := hs.1.trans hs.2
  exact tracePath_tendstoUniformlyOn (w.continuousOn_operator hB) (w.source_integrable hab hG)
    ι R J (fun i => (w' i).continuousOn_operator hB)
    (fun i => (w' i).source_integrable hab (hG' i)) hs hs' ht ht' hne
    (h.generator_integral hab hB) (h.source_integral hab hG hG' hg) hu hv hy hz

end Exterior
end GsqgSingular.Propagator

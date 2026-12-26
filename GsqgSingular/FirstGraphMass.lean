/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.FirstGraphFixed
public import GsqgSingular.FirstGraphScale
public import GsqgSingular.Horizontal.LatticeMeasure
public import GsqgSingular.Horizontal.Stability

@[expose] public section

/-!
# The complete space of corrections on the full first lattice

The physical Fourier space is unchanged. Every operation on a
representative is evaluated at a genuine atom. The weighted mass and
the norm of the complete space are compared before any summations are
used in the contraction argument.
-/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 800000
open Set MeasureTheory
open scoped ENNReal
namespace GsqgSingular.FirstGraph.Scale
open Horizontal Horizontal.VerticalJet Horizontal.Weights Propagator
open Horizontal.Capped (Grid)

abbrev Path (p : Scale) (G : Grid) (E : Set ℝ) [CompactSpace E] (M : ℕ) :=
  p.W.Space G.measure E M

variable (p : Scale) {G : Grid} {E : Set ℝ} [CompactSpace E] {M : ℕ}
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (ι : Jet E M →L[ℝ] H) {C : ℝ}

def raw (u : p.Path G E M) (i : ℤ) := coeff u (G.freq i)

def mode (u : p.Path G E M) (i : ℤ) := p.rebase (p.raw u i)

def item (u : p.Path G E M) (i : ℤ) := p.total ι (G.freq i) (p.mode u i)

def mass (u : p.Path G E M) := ∑' i, p.item ι u i

theorem raw_add (u v : p.Path G E M) (i : ℤ) :
    p.raw (u+v) i = p.raw u i + p.raw v i :=
  Mixed.ae_atoms_iff.mp (coeff_add u v) i

theorem raw_sub (u v : p.Path G E M) (i : ℤ) :
    p.raw (u-v) i = p.raw u i - p.raw v i :=
  Mixed.ae_atoms_iff.mp (coeff_sub u v) i

@[simp] theorem raw_zero (i : ℤ) : p.raw (0 : p.Path G E M) i = 0 := by
  simpa only [sub_self] using p.raw_sub (0 : p.Path G E M) 0 i

@[simp] theorem raw_neg (u : p.Path G E M) (i : ℤ) :
    p.raw (-u) i = -p.raw u i := by
  simpa only [zero_sub,p.raw_zero] using p.raw_sub (0 : p.Path G E M) u i

theorem mode_add (u v : p.Path G E M) (i : ℤ) :
    p.mode (u+v) i = p.mode u i + p.mode v i := by
  rw [mode,p.raw_add,p.rebase_add]; rfl

theorem mode_sub (u v : p.Path G E M) (i : ℤ) :
    p.mode (u-v) i = p.mode u i - p.mode v i := by
  rw [mode,p.raw_sub,p.rebase_sub]; rfl

@[simp] theorem mode_zero (i : ℤ) : p.mode (0 : p.Path G E M) i = 0 := by
  rw [mode,p.raw_zero,p.rebase_zero]

@[simp] theorem mode_neg (u : p.Path G E M) (i : ℤ) : p.mode (-u) i = -p.mode u i := by
  rw [mode,p.raw_neg,p.rebase_neg]; rfl

theorem ext {u v : p.Path G E M} (h : ∀ i, p.mode u i = p.mode v i) : u = v := by
  apply eq_of_coeff_ae
  apply Mixed.ae_atoms_iff.mpr
  intro i
  change p.raw u i = p.raw v i
  simpa only [mode,restore_rebase] using congrArg p.restore (h i)

theorem ordinary (u : p.Path G E M) :
    HasSum (fun i => p.W.envelope (G.freq i) (p.raw u i)) ‖u‖ := by
  have h := finite_coeff u
  have he := h.mass_eq
  rw [mass_coeff,ENNReal.ofReal_eq_ofReal_iff (norm_nonneg _)
    (integral_nonneg fun k => p.W.envelope_nonneg k _)] at he
  have hs := (Mixed.integrable_atoms_iff _).mp h.envelope
  change Summable (fun i => ‖p.W.envelope (G.freq i) (p.raw u i)‖) at hs
  simp only [Real.norm_of_nonneg (p.W.envelope_nonneg _ _)] at hs
  exact hs.hasSum_iff.mpr (he.trans (Mixed.integral_atoms h.envelope)).symm

theorem raw_bound (u : p.Path G E M) (i : ℤ) :
    ‖p.raw u i‖ ≤ p.W.bound * ‖u‖ := by
  have h := sum_le_hasSum {i} (fun _ _ => p.W.envelope_nonneg _ _) (p.ordinary u)
  rw [Finset.sum_singleton] at h
  exact (p.W.norm_le_envelope _ _).trans (mul_le_mul_of_nonneg_left h p.W.bound_pos.le)

theorem continuous_raw (i : ℤ) :
    Continuous (fun u : p.Path G E M => p.raw u i) := by
  refine (LipschitzWith.of_dist_le_mul (K := ⟨p.W.bound,p.W.bound_pos.le⟩) ?_).continuous
  intro u v
  rw [dist_eq_norm,dist_eq_norm,← p.raw_sub]
  exact p.raw_bound _ _

theorem item_nonneg (u : p.Path G E M) (i : ℤ) : 0 ≤ p.item ι u i :=
  p.total_nonneg _ _ _

theorem mass_nonneg (u : p.Path G E M) : 0 ≤ p.mass ι u := tsum_nonneg (p.item_nonneg _ _)

theorem item_add (u v : p.Path G E M) (i : ℤ) :
    p.item ι (u+v) i ≤ p.item ι u i + p.item ι v i := by
  rw [item,p.mode_add]
  exact p.total_add _ _ _ _

@[simp] theorem item_neg (u : p.Path G E M) (i : ℤ) : p.item ι (-u) i = p.item ι u i := by
  simp only [item,p.mode_neg,p.total_neg]

@[simp] theorem mass_neg (u : p.Path G E M) : p.mass ι (-u) = p.mass ι u :=
  tsum_congr (p.item_neg _ _)

section

variable (hc : 0 ≤ C) (hι : Dominated ι C)
include hc hι

theorem hasSum (u : p.Path G E M) : HasSum (p.item ι u) (p.mass ι u) :=
  (Summable.of_nonneg_of_le (p.item_nonneg _ _) (fun i =>
    p.total_bound ι hc hι (G.freq i) (p.raw u i))
    ((p.ordinary u).summable.mul_left (p.upperCost M C))).hasSum

theorem mass_le (u : p.Path G E M) : p.mass ι u ≤ p.upperCost M C * ‖u‖ :=
  hasSum_le (fun i => p.total_bound ι hc hι (G.freq i) (p.raw u i))
    (p.hasSum ι hc hι u) ((p.ordinary u).mul_left _)

theorem norm_le (u : p.Path G E M) : ‖u‖ ≤ p.lowerCost M * p.mass ι u :=
  hasSum_le (fun i => p.envelope_total ι (G.freq i) (p.raw u i))
    (p.ordinary u) ((p.hasSum ι hc hι u).mul_left _)

theorem mass_add (u v : p.Path G E M) :
    p.mass ι (u+v) ≤ p.mass ι u + p.mass ι v :=
  hasSum_le (p.item_add _ _ _) (p.hasSum ι hc hι (u+v))
    ((p.hasSum ι hc hι u).add (p.hasSum ι hc hι v))

def gauge (G : Grid) : Gauge (p.Path G E M) where
  mass := p.mass ι
  up := p.upperCost M C
  down := p.lowerCost M
  up_nonneg := p.upperCost_nonneg M hc
  down_nonneg := (p.lowerCost_pos M).le
  nonneg := p.mass_nonneg ι
  upper := p.mass_le ι hc hι
  lower := p.norm_le ι hc hι
  triangle := p.mass_add ι hc hι
  neg := p.mass_neg ι

theorem energy_sum (u : p.Path G E M) :
    Summable (fun i => p.energy ι (G.freq i) (p.mode u i)) ∧
    (∑' i, p.energy ι (G.freq i) (p.mode u i)) ≤ p.L^5 * p.mass ι u := by
  have hh := (p.hasSum ι hc hι u).mul_left (p.L^5)
  have he (i : ℤ) := p.energy_le_total ι (G.freq i) (p.mode u i)
  have hs := Summable.of_nonneg_of_le (fun i => p.energy_nonneg ι (G.freq i) (p.mode u i))
    he hh.summable
  exact ⟨hs,hasSum_le he hs.hasSum hh⟩

theorem jet_sum (u : p.Path G E M) {j : ℕ} (hj : j ≤ M) :
    Summable (fun i => p.jet (G.freq i) (p.mode u i) j) ∧
    (∑' i, p.jet (G.freq i) (p.mode u i) j) ≤ p.mass ι u := by
  have hh := p.hasSum ι hc hι u
  have he (i : ℤ) := p.jet_le_total ι (G.freq i) (p.mode u i) hj
  have hs := Summable.of_nonneg_of_le (fun i => p.jet_nonneg (G.freq i) (p.mode u i) j)
    he hh.summable
  exact ⟨hs,hasSum_le he hs.hasSum hh⟩

end

/-- Construct an element of the Banach space from any summable
collection of selected coefficient paths. -/
theorem realize {F : ℤ → C(p.I,Jet E M)}
    (hs : Summable (fun i => p.total ι (G.freq i) (F i))) :
    ∃ u : p.Path G E M, ∀ i, p.mode u i = F i := by
  let f : ℝ → C(p.J,Jet E M) :=
    Function.extend G.freq (fun i => p.restore (F i)) (fun _ => 0)
  have he (i : ℤ) : f (G.freq i) = p.restore (F i) :=
    G.freq_injective.extend_apply _ _ i
  have hf : p.W.Finite G.measure f := by
    have hm : StronglyMeasurable f :=
      G.embedding.stronglyMeasurable_extend StronglyMeasurable.of_discrete stronglyMeasurable_const
    refine (Weights.finite_iff hm.aestronglyMeasurable).mpr ((Mixed.integrable_atoms_iff _).mpr ?_)
    change Summable (fun i => ‖p.W.envelope (G.freq i) (f (G.freq i))‖)
    simp only [he,Real.norm_of_nonneg (p.W.envelope_nonneg _ _)]
    refine Summable.of_nonneg_of_le (fun _ => p.W.envelope_nonneg _ _) ?_
      (hs.mul_left (p.lowerCost M))
    intro i
    simpa only [p.rebase_restore] using p.envelope_total ι (G.freq i) (p.restore (F i))
  refine ⟨hf.toSpace,fun i => ?_⟩
  have h₁ : coeff hf.toSpace (G.freq i) = f (G.freq i) :=
    Mixed.ae_atoms_iff.mp (coeff_toSpace hf) i
  rw [mode,raw,h₁,he,p.rebase_restore]

end GsqgSingular.FirstGraph.Scale

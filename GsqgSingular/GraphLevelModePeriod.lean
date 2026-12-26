/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.GraphLevelModeLinear
public import GsqgSingular.RieszFold
public import GsqgSingular.RieszUSum
public import GsqgSingular.BandDensity
public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

/-!
# Identification with the image sums of (fs:periodic)

The horizontal zero mode uses the periodized velocity after cancellation
of the positive and negative sheets. The nonzero modes use the periodized
block kernels. No divergent series of zero-frequency potentials occurs.
-/

noncomputable section
open Set MeasureTheory Filter
open scoped Real ENNReal
namespace GsqgSingular.GraphLevel.ErrorMode
open Horizontal Horizontal.VerticalJet

variable {ε α δ L y B : ℝ} {j : ℤ} {φ : ℝ → ℝ} {a : ℝ → ℂ}

theorem zero_mode_real (α δ v : ℝ) :
    Riesz.modeError α δ 0 v = (Riesz.zeroKernel α false δ 0 v : ℂ) := by
  have he : Riesz.unitModeJet α 0 0 (δ*v) =
      ((∫ x : ℝ, Riesz.lineJet α 0 (δ*v) x : ℝ) : ℂ) := by
    simp [Riesz.unitModeJet,Riesz.modeIntegrand,Riesz.wave,integral_complex_ofReal]
  simp [Riesz.modeError,Riesz.modeErrorJet,Riesz.zeroKernel,Riesz.angularJet,
    he,Complex.real_smul]

/-- The graph correction to the shear is the signed reflected average. -/
theorem zero_mode_integral (H : Period α L δ) (h : Band.Bump ε φ)
    (hw : ∀ t ∈ domain ε, |y-t| ≤ 3) :
    blockIntegral α δ 0 y (fun t => (signedDensity φ t:ℂ)) =
      (Riesz.averaged (Band.density φ) α false δ 0 y:ℂ) := by
  let u := fun t => ((φ t ^ 2 : ℝ):ℂ)
  have hm : Measurable u := Complex.measurable_ofReal.comp (h.smooth.continuous.pow 2).measurable
  obtain ⟨M,hM⟩ := GraphKernel.bump_bound h
  have h₁ (t : ℝ) (ht : u t ≠ 0) : |y-t| ≤ 3 :=
    hw _ (Or.inr (h.support (show φ t ≠ 0 from fun hz => ht (by simp [u,hz]))))
  have h₂ (t : ℝ) (ht : u (-t) ≠ 0) : |y-t| ≤ 3 := by
    have hp := abs_lt.mp ((h.active (-t)).mp (fun hz => ht (by simp [u,hz])))
    exact hw t (Or.inl ⟨by linarith [hp.1], by linarith [hp.2]⟩)
  let F := blockDensity α δ 0 y u
  let G := blockDensity α δ 0 y (fun t => u (-t))
  have hi : Integrable F := (source_transform H 0 hm hM h₁).1
  have hg : Integrable G := (source_transform (u := fun t => u (-t))
    H 0 (hm.comp measurable_neg) (fun t => hM (-t)) h₂).1
  have he : blockDensity α δ 0 y (fun t => (signedDensity φ t:ℂ)) =
      fun t => F t - G t := by
    funext t
    simp only [F,G,blockDensity,u,signedDensity,Complex.ofReal_sub,mul_sub]
  rw [blockIntegral,he,integral_sub hi hg,← integral_neg_eq_self G volume,
    ← integral_sub hi hg.comp_neg,Riesz.averaged,Band.density,
    integral_withDensity_eq_integral_toReal_smul₀ h.integrable.aemeasurable.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top), ← integral_complex_ofReal]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  simp only [F,G,blockDensity,zero_mode_real,u,sub_neg_eq_add,neg_neg,
    ENNReal.toReal_ofReal (sq_nonneg _),smul_eq_mul,Riesz.pairK,Complex.ofReal_mul,
    Complex.ofReal_sub]
  ring

/-- The genuine zero mode acting on the signed profile produces exactly
the periodized shear, including its value on each active sheet. -/
theorem periodicShear_eq_U (H : Period α L δ) (h : Band.Bump ε φ)
    (hε : ε ≤ 1/10) (hy : y ∈ domain ε) :
    periodicShear α L δ φ y = (Riesz.periodicU (Band.density φ) (α-1) L y : ℂ) := by
  have hp := h.probability
  have hd : δ ≤ 1/5 := by
    linarith only [Real.pi_lt_four,H.hs,mul_lt_mul_of_pos_left H.hl H.hd]
  have hy' : |y| < 7/2 := by
    rcases hy with hz|hz <;> rw [abs_lt] <;> constructor <;> linarith [hz.1,hz.2]
  have he := Riesz.periodicU_eq H.ha H.hb (by linarith : ε ≤ 1/4)
    h.profile H.hd hd H.hs hy'
  rw [periodicShear_eq H h hε hy,zero_mode_integral H h (GraphKernel.domain_width hε hy),
    ← he,Complex.ofReal_sub]
  ring

def foldedRow (q L κ : ℝ) (a : ℝ → ℂ) (y z : ℝ) :=
  (Riesz.periodicBlock q L κ (y-z) : ℂ) * (Real.sign z : ℂ) * a z

def foldedAction (ν : Measure ℝ) (q L κ : ℝ) (a : ℝ → ℂ) (y : ℝ) :=
  Complex.I * (κ : ℂ) * ((∫ z, foldedRow q L κ a y z ∂Band.both ν) -
    (Riesz.periodicU ν q L y : ℂ) * a y)

theorem folded_row_eq (H : Period α L δ) (h : Band.Bump ε φ) (hε : ε ≤ 1/10)
    (hj : j ≠ 0) (hy : y ∈ domain ε) (a : ℝ → ℂ) :
    periodicBlockDensity α L δ (δ*j) y (fun t => (signedDensity φ t:ℂ)*a t) =ᵐ[volume]
      fun z => Band.evenBump φ z ^ 2 • foldedRow (α-1) L (δ*j) a y z := by
  filter_upwards [(Set.countable_singleton y).ae_notMem volume] with z hz
  have hn : y-z ≠ 0 := sub_ne_zero.mpr (Ne.symm (show z ≠ y from hz))
  unfold periodicBlockDensity foldedRow
  by_cases ht : z ∈ domain ε
  · have hsep : |y-z| ≤ L/2 := (GraphKernel.domain_width hε hy z ht).trans (by linarith [H.hl])
    rw [Riesz.periodicMode_eq_periodicBlock H.ha H.hb H.hd H.pos H.hs hj hsep hn]
    simp only [signedDensity_eq h hε,Complex.real_smul]
    push_cast
    ring
  · have he : Band.evenBump φ z = 0 := by
      have hz₁ : φ z = 0 := by_contra fun hn => ht (Or.inr (h.support hn))
      have hz₂ : φ (-z) = 0 := by
        by_contra hn
        have hm := abs_lt.mp ((h.active (-z)).mp hn)
        exact ht (Or.inl ⟨by linarith [hm.1],by linarith [hm.2]⟩)
      simp [Band.evenBump,hz₁,hz₂]
    simp [GraphKernel.signed_support h ht,he]

theorem folded_action (H : Period α L δ) (h : Band.Bump ε φ) (hε : ε ≤ 1/10)
    (hj : j ≠ 0) (hy : y ∈ domain ε) (hm : Measurable a)
    (hB : ∀ z, ‖a z‖ ≤ B) :
    let b := fun t => (signedDensity φ t : ℂ) * a t
    Integrable (foldedRow (α-1) L (δ*j) a y) (Band.both (Band.density φ)) ∧
      Complex.I * ↑(δ*(j:ℝ)) * (-periodicShear α L δ φ y * a y +
        periodicBlockIntegral α L δ (δ*j) y b) =
        foldedAction (Band.density φ) (α-1) L (δ*j) a y := by
  intro b
  obtain ⟨M,hp⟩ := GraphKernel.signed_profile h
  have hab (t : ℝ) : ‖b t‖ ≤ M*B := (norm_mul _ _).trans_le
    (mul_le_mul (hp.bound t) (hB t) (norm_nonneg _) hp.nonneg)
  have hs (t : ℝ) (ht : b t ≠ 0) : |y-t| ≤ 3 :=
    GraphKernel.domain_width hε hy t
      (by_contra fun hn => ht (by simp [b,GraphKernel.signed_support h hn]))
  have hi := (periodicBlock_eq (u := b) H (δ*j)
    (hp.continuous.measurable.mul hm) hab hs).1
  have he := folded_row_eq H h hε hj hy a
  refine ⟨(h.graph_integrable hε).mpr (hi.congr he),?_⟩
  have hI : periodicBlockIntegral α L δ (δ*j) y b =
      ∫ z, foldedRow (α-1) L (δ*j) a y z ∂Band.both (Band.density φ) := by
    rw [h.graph_integral hε]
    exact integral_congr_ae he
  rw [periodicShear_eq_U H h hε hy,hI,foldedAction]
  ring

end GsqgSingular.GraphLevel.ErrorMode

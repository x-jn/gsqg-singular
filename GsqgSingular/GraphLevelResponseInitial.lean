/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.GraphLevelResponseSpatial

@[expose] public section

/-!
# Higher initial traces on the first lattice

Only the initial coefficients need to have the extra vertical derivatives
and weighted summability. The grid spacing does not enter the estimate.
-/

noncomputable section
open Set MeasureTheory
open scoped ENNReal
namespace GsqgSingular.GraphLevel.ErrorMode.Time
open Horizontal Horizontal.VerticalJet Horizontal.Weights Horizontal.StarProduct
open Horizontal.KernelData (Strip)

variable {S ε l B : ℝ} {W : Weights (J S)} {m M N : ℕ} {hN : 0 < N} {h : 0 ≤ S}

set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 950000

def startWeight (N m : ℕ) (g : ℤ → Jet (domain ε) m) (i : ℤ) : ℝ :=
  (1 + |(i:ℝ)/N|)^m * ‖g i‖

def InitialJet (h : 0 ≤ S) (u : Strip W (Mixed.first N hN) ε M)
    (m : ℕ) (g : ℤ → Jet (domain ε) m) : Prop :=
  ∀ (i : ℤ) (y : domain ε), value 0 (coeff u ((i:ℝ)/N) ⟨0,left_mem_Icc.mpr h⟩) y =
    value 0 (g i) y

def startWeights (S : ℝ) (hl : 0 < l) : Weights (J S) where
  «ω» := ContinuousMap.const _ l
  ρ := ContinuousMap.const _ 0
  w := ContinuousMap.const _ 1
  ω_pos _ := hl
  ρ_nonneg _ := le_rfl
  w_pos _ := zero_lt_one

theorem startWeight_bound (hl : 0 < l) (g : ℤ → Jet (domain ε) m) (i : ℤ) :
    A l ((i:ℝ)/N) (g i) ≤ (1+l)^m * startWeight N m g i := by
  refine (A_le hl.le _ _).trans ?_
  unfold startWeight
  rw [← mul_assoc,← mul_pow]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  exact pow_le_pow_left₀ (P_nonneg hl.le _) (by unfold P; nlinarith [abs_nonneg ((i:ℝ)/N)]) _

theorem start_extension (hN : 0 < N) (hl : 0 < l) (g : ℤ → Jet (domain ε) m)
    (hg : Summable (startWeight N m g)) (hb : ∑' i, startWeight N m g i ≤ B) :
    ∃ v : Strip (startWeights S hl) (Mixed.first N hN) ε m,
      (∀ (i : ℤ) (t : J S), coeff v ((i:ℝ)/N) t = g i) ∧ ‖v‖ ≤ (1+l)^m * B := by
  let V := startWeights S hl
  let a := Mixed.firstGrid N hN
  let f : ℝ → Curves S ε m :=
    Function.extend a (fun i => ContinuousMap.const _ (g i)) (fun _ => 0)
  have hf (i : ℤ) : f (a i) = ContinuousMap.const _ (g i) :=
    a.injective.extend_apply _ _ i
  have h₀ (i : ℤ) : 0 ≤ (1+l)^m * startWeight N m g i := by
    unfold startWeight
    positivity
  have hs := hg.mul_left ((1+l)^m)
  have hi : Integrable f (Mixed.first N hN) := by
    apply (Mixed.integrable_atoms_iff a).mpr
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ?_ hs
    intro i
    rw [hf]
    apply (ContinuousMap.norm_le _ (h₀ i)).mpr
    exact fun _ => (norm_le_A hl.le _ _).trans (startWeight_bound hl g i)
  have hu (i : ℤ) : V.envelope (a i) (f (a i)) ≤ (1+l)^m * startWeight N m g i := by
    rw [hf]
    apply V.envelope_le _ _ (h₀ i)
    intro t
    change Real.exp (0 * |a i|) / 1 * A l (a i) (g i) ≤ _
    rw [zero_mul,Real.exp_zero,div_one,one_mul]
    exact startWeight_bound hl g i
  have hsum := Summable.of_nonneg_of_le (fun i => V.envelope_nonneg (a i) (f (a i))) hu hs
  have hfin : V.Finite (Mixed.first N hN) f := by
    apply (Weights.finite_iff hi.aestronglyMeasurable).mpr
    apply (Mixed.integrable_atoms_iff a).mpr
    simp only [Real.norm_of_nonneg (V.envelope_nonneg _ _)]
    exact hsum
  refine ⟨hfin.toSpace,?_,?_⟩
  · intro i t
    have hx := (Mixed.ae_atoms_iff (g := a)).mp (coeff_toSpace hfin) i
    change coeff hfin.toSpace (a i) t = _
    rw [hx,hf]
    rfl
  · have he := (norm_toSpace hfin).trans hfin.mass_eq
    have hn : 0 ≤ ∫ k, V.envelope k (f k) ∂Mixed.first N hN :=
      integral_nonneg (fun k => V.envelope_nonneg k (f k))
    have he' := (ENNReal.ofReal_eq_ofReal_iff (norm_nonneg _) hn).mp he
    refine he'.trans_le ?_
    refine (Mixed.integral_atoms (g := a) hfin.envelope).trans_le ?_
    refine (hsum.tsum_le_tsum hu hs).trans ?_
    rw [tsum_mul_left]
    exact mul_le_mul_of_nonneg_left hb (by positivity)

namespace InitialJet
variable {u v : Strip W (Mixed.first N hN) ε M} {g g' : ℤ → Jet (domain ε) m}

theorem bound (hu : InitialJet h u m g) (he : 0 < ε) (he' : ε ≤ 1/10)
    (hl : 0 < l) (hg : Summable (startWeight N m g)) (hb : ∑' i, startWeight N m g i ≤ B) :
    Estimates.Bounded (Estimates.domain ε) m ((2*(1+l))^m * B)
      (Estimates.rescale (shifted S (column h u 0)) (-S) l) := by
  let t : J S := ⟨0,left_mem_Icc.mpr h⟩
  obtain ⟨w,hw,hb'⟩ := start_extension (S := S) hN hl g hg hb
  have hd : Estimates.Bounded (Estimates.domain ε) m ((2*(1+l))^m * B)
      (Estimates.rescale (column h w 0) t l) := by
    have hD := rescaled_bound h he he' w t
    change Estimates.Bounded (Estimates.domain ε) m (2^m * 1 * ‖w‖)
      (Estimates.rescale (column h w 0) t l) at hD
    apply hD.enlarge
    rw [mul_one,mul_pow,mul_assoc]
    exact mul_le_mul_of_nonneg_left hb' (by positivity)
  apply hd.congr
  intro p hp
  let y : domain ε := ⟨p.2,bands_eq_domain ε ▸ (show p.2 ∈ bands ε from hp.2)⟩
  have hv : value 0 (synth (Mixed.first N hN) (atTime u t) (l*p.1)) p.2 =
      value 0 (synth (Mixed.first N hN) (atTime w t) (l*p.1)) p.2 := by
    rw [← GraphKernel.synth_value ((KernelData.atTime_data u t).integrable (W.ω_pos t).le),
      ← GraphKernel.synth_value ((KernelData.atTime_data w t).integrable ((startWeights S hl).ω_pos t).le)]
    apply integral_congr_ae
    apply (Mixed.ae_atoms_iff (g := Mixed.firstGrid N hN)).mpr
    intro i
    simp only [Mixed.firstGrid_apply,atTime,hw]
    exact congrArg (GraphKernel.phase ((↑i/N)*(l*p.1)) * ·) (hu i y)
  rw [synth_atTime,synth_atTime] at hv
  change column h u 0 ((-S+S,l*p.1),p.2) = column h w 0 ((t,l*p.1),p.2)
  rw [neg_add_cancel]
  simpa only [column,projIcc_of_mem h (left_mem_Icc.mpr h),projIcc_of_mem h t.property]
    using! congrArg Complex.re hv

theorem difference (hu : InitialJet h u m g) (hv : InitialJet h v m g') :
    InitialJet h (u-v) m (g-g') := by
  intro i y
  have hd := (Mixed.ae_atoms_iff (g := Mixed.firstGrid N hN)).mp (coeff_sub u v) i
  rw [Mixed.firstGrid_apply] at hd
  rw [hd,Pi.sub_apply,Pi.sub_apply]
  let t : J S := ⟨0,left_mem_Icc.mpr h⟩
  change value 0 (coeff u ((i:ℝ)/N) t - coeff v ((i:ℝ)/N) t) y =
    value 0 (g i - g' i) y
  rw [value_sub,value_sub,Pi.sub_apply,Pi.sub_apply]
  exact congrArg₂ (· - ·) (hu i y) (hv i y)

theorem add (hu : InitialJet h u m g) (hv : InitialJet h v m g') :
    InitialJet h (u+v) m (g+g') := by
  intro i y
  have hd := (Mixed.ae_atoms_iff (g := Mixed.firstGrid N hN)).mp (coeff_add u v) i
  rw [Mixed.firstGrid_apply] at hd
  rw [hd,Pi.add_apply,Pi.add_apply]
  let t : J S := ⟨0,left_mem_Icc.mpr h⟩
  change value 0 (coeff u ((i:ℝ)/N) t + coeff v ((i:ℝ)/N) t) y =
    value 0 (g i + g' i) y
  rw [value_add,value_add,Pi.add_apply,Pi.add_apply]
  exact congrArg₂ (· + ·) (hu i y) (hv i y)

theorem sub (hu : InitialJet h u m g) (hv : InitialJet h v m g') (he : 0 < ε)
    (he' : ε ≤ 1/10) (hl : 0 < l) (hg : Summable (startWeight N m (g-g')))
    (hb : ∑' i, startWeight N m (g-g') i ≤ B) :
    Estimates.Bounded (Estimates.domain ε) m ((2*(1+l))^m * B)
      (Estimates.rescale (shifted S (column h u 0)) (-S) l -
       Estimates.rescale (shifted S (column h v 0)) (-S) l) := by
  apply ((hu.difference hv).bound he he' hl hg hb).congr
  intro z hz
  let t : J S := ⟨0,left_mem_Icc.mpr h⟩
  let y : domain ε := ⟨z.2,bands_eq_domain ε ▸ (show z.2 ∈ bands ε from hz.2)⟩
  have hx := column_add h (u-v) v t (l*z.1) y
  rw [sub_add_cancel] at hx
  simp only [Pi.sub_apply,Estimates.rescale,shifted,Function.comp_apply,event,neg_add_cancel]
  exact sub_eq_iff_eq_add.mpr hx

end InitialJet
end GsqgSingular.GraphLevel.ErrorMode.Time

/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.BandSmoothRecover
public import GsqgSingular.BandSmoothJet
public import GsqgSingular.MonotoneBandPointContinuous
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

@[expose] public section

/-!
# Normalizing a continuous representative

The real part on the positive interval fixes the phase, while
the maximum on the union of the closed intervals fixes the scale.
-/

noncomputable section
open Set MeasureTheory Filter
open scoped InnerProductSpace ComplexConjugate ContDiff
namespace GsqgSingular.Band
open Horizontal.VerticalJet

variable {ε q R k a : ℝ} {φ : ℝ → ℝ} {g : ℝ → ℂ} {x y : Space (density φ)}

theorem Bump.symmetry_of_parity (h : Bump ε φ) (hε : 0 < ε) (hg : Continuous g)
    (he : g =ᵐ[both (density φ)] parity x y) :
    ∀ z ∈ domain ε, g (-z) = -conj (g z) := by
  have hp : ∀ z ∈ I ε, g (-z) = -conj (g z) := by
    refine h.eqOn_of_ae hε (f := fun z => g (-z)) (g := fun z => -conj (g z))
      (by fun_prop) (by fun_prop) ?_
    obtain ⟨hp,hn⟩ := ae_add_measure_iff.mp he
    filter_upwards [hp,(MeasurableEquiv.neg ℝ).measurableEmbedding.ae_map_iff.mp hn] with z hz hz'
    change g (-z) = parity x y (-z) at hz'
    rw [hz',hz,parity_neg]
  rintro z (hz|hz)
  · have hz' : -z ∈ I ε := by
      obtain ⟨h₁,h₂⟩ := hz
      exact ⟨by linarith,by linarith⟩
    have h₁ := hp (-z) hz'
    rw [neg_neg] at h₁
    rw [h₁,map_neg,starRingEnd_self_apply,neg_neg]
  exact hp z hz

theorem Bump.real_of_parity (h : Bump ε φ) (s : Scales q R ε) (hg : Continuous g)
    (he : g =ᵐ[both (density φ)] parity x y)
    (hx : ∀ᵐ z ∂density φ, x z ∈ Icc (1/8 : ℝ) 2) :
    ∀ z ∈ I ε, (g z).re ∈ Icc (1/8 : ℝ) 2 := by
  refine h.Icc_of_ae s.pos (f := fun z => (g z).re) (by fun_prop) ?_
  filter_upwards [(ae_add_measure_iff.mp he).1,hx,h.profile.strip] with z he' hx' hz
  rw [he',parity_pos x y (by linarith [(s.point hz).1])]
  simpa using hx'

def waveFloor (D : ℕ → ℝ) := (|D 0| + 1)⁻¹ * (1/8)
def waveCeiling (D : ℕ → ℝ) := jetSum (fun n => 8 * |D n|)

theorem waveFloor_pos (D : ℕ → ℝ) : 0 < waveFloor D := by unfold waveFloor; positivity

theorem normalize_wave (s : Scales q R ε) (h : Bump ε φ) {D : ℕ → ℝ}
    (he : g =ᵐ[both (density φ)] parity x y)
    (hm : GraphMode (density φ) q k 0 a g) (hd : ContDiff ℝ ∞ g)
    (hb : ∀ n : ℕ, ∀ z : ℝ, ‖iteratedDeriv n g z‖ ≤ D n)
    (hx : ∀ᵐ z ∂density φ, x z ∈ Icc (1/8 : ℝ) 2) :
    ∃ (f : ℝ → ℂ) (t : ℝ), 0 < t ∧ (f =ᵐ[both (density φ)] t • parity x y) ∧
      SmoothWave ε φ q k a f ∧ (∀ z ∈ I ε, waveFloor D ≤ (f z).re) ∧
      ∀ m, JetBound ε f m (waveCeiling D m) := by
  have hs := h.symmetry_of_parity s.pos hd.continuous he
  have hr := h.real_of_parity s hd.continuous he hx
  have h1 : (1:ℝ) ∈ I ε := ⟨by linarith [s.pos],by linarith [s.pos]⟩
  have hc : IsCompact (domain ε) := isCompact_Icc.union isCompact_Icc
  obtain ⟨w,hw,hmax⟩ := hc.exists_isMaxOn ⟨1,Or.inr h1⟩ hd.continuous.norm.continuousOn
  have hl : 1/8 ≤ ‖g w‖ := ((hr _ h1).1.trans (Complex.re_le_norm _)).trans (hmax (Or.inr h1))
  have hu : ‖g w‖ ≤ |D 0| + 1 := by
    have h₀ := hb 0 w
    rw [iteratedDeriv_zero] at h₀
    linarith [le_abs_self (D 0)]
  have hp : 0 < ‖g w‖ := lt_of_lt_of_le (by norm_num) hl
  let t := ‖g w‖⁻¹
  have ht : 0 < t := inv_pos.mpr hp
  have ht' : t ≤ 8 := (inv_le_comm₀ hp (by norm_num : (0:ℝ)<8)).mpr (by norm_num; exact hl)
  have ht'' : (|D 0| + 1)⁻¹ ≤ t := inv_anti₀ hp hu
  have hr' (z : ℝ) (hz : z ∈ I ε) : waveFloor D ≤ ((t • g) z).re := by
    rw [Pi.smul_apply,Complex.real_smul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
      zero_mul,sub_zero]
    exact mul_le_mul ht'' (hr z hz).1 (by norm_num) ht.le
  have hd' : ContDiff ℝ ∞ (t • g) := contDiff_const.smul hd
  refine ⟨t • g,t,ht,?_,⟨hd',hm.smul_congr ht.ne' EventuallyEq.rfl,?_,?_,?_,?_⟩,hr',?_⟩
  · filter_upwards [he] with z hz
    rw [Pi.smul_apply,Pi.smul_apply,hz]
  · intro z hz
    rw [Pi.smul_apply,norm_smul,Real.norm_of_nonneg ht.le]
    exact (mul_le_mul_of_nonneg_left (hmax hz) ht.le).trans (inv_mul_cancel₀ hp.ne').le
  · exact ⟨w,hw,by rw [Pi.smul_apply,norm_smul,Real.norm_of_nonneg ht.le,inv_mul_cancel₀ hp.ne']⟩
  · intro z hz
    simp [Complex.real_smul,hs z hz]
  · exact fun z hz => (waveFloor_pos D).trans_le (hr' z hz)
  intro m
  refine jet_bound_of_derivatives s (hd'.of_le (by simp)) _ ?_
  intro n _ z _
  rw [iteratedDeriv_const_smul (hd.of_le (by simp : (n:ℕ∞ω) ≤ ∞)).contDiffAt t,
    norm_smul,Real.norm_of_nonneg ht.le]
  exact mul_le_mul ht' ((hb n z).trans (le_abs_self _)) (norm_nonneg _) (by norm_num)

end GsqgSingular.Band

/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.RieszProfileJet

@[expose] public section

/-!
# Cancellation of every positive derivative of the upper source

In the j-th derivative we retain exactly one term involving the
j-th derivative of the graph. All other terms have lower order.
-/

noncomputable section
open Set MeasureTheory Real Filter
open scoped Topology ContDiff
namespace GsqgSingular.Riesz
open Band (Scales Bump)

variable {α L R ε x A B : ℝ} {φ f g : ℝ → ℝ} {j : ℕ}

def crossJet (f g : ℝ → ℝ) (j : ℕ) (z : ℝ) :=
  iteratedDeriv j (f*g) z - f z * iteratedDeriv j g z

def binomialCost (j : ℕ) := ∑ i ∈ Finset.range j, (j.choose (i+1) : ℝ)
theorem binomialCost_nonneg (j : ℕ) : 0 ≤ binomialCost j := by unfold binomialCost; positivity

theorem crossJet_le (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hA : 0 ≤ A) (_hB : 0 ≤ B) (ha : ∀ i ≤ j, |iteratedDeriv i f x| ≤ A)
    (hb : ∀ i < j, |iteratedDeriv i g x| ≤ B) :
    |crossJet f g j x| ≤ binomialCost j * A * B := by
  have hf' : ContDiff ℝ j f := hf.of_le (by simp)
  have hg' : ContDiff ℝ j g := hg.of_le (by simp)
  rw [crossJet,iteratedDeriv_mul hf'.contDiffAt hg'.contDiffAt,Finset.sum_range_succ',
    Nat.choose_zero_right,Nat.cast_one,one_mul,iteratedDeriv_zero,Nat.sub_zero,add_sub_cancel_right,
    binomialCost,Finset.sum_mul,Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => ?_)
  have hi' := Finset.mem_range.mp hi
  rw [abs_mul,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (ha _ (by omega)) (Nat.cast_nonneg _))
    (hb _ (by omega)) (abs_nonneg _) (by positivity)

theorem upperSource_smooth (p : Bump ε φ) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (upperSource φ f) := (p.smooth.pow 2).mul hf

theorem upper_support (p : Bump ε φ) {z : ℝ} (hz : z ∉ Band.I ε) : φ z = 0 := by
  by_contra h
  obtain ⟨hl,hu⟩ := abs_lt.mp ((p.active z).mp h)
  exact hz ⟨by linarith,by linarith⟩

theorem upperSource_jet_zero (p : Bump ε φ) (f : ℝ → ℝ) (j : ℕ)
    {z : ℝ} (hz : z ∉ Band.I ε) : iteratedDeriv j (upperSource φ f) z = 0 := by
  have he : upperSource φ f =ᶠ[𝓝 z] (0:ℝ → ℝ) := by
    filter_upwards [(show IsClosed (Band.I ε) from isClosed_Icc).isOpen_compl.mem_nhds hz] with x hx
    simp [upperSource,upper_support p hx]
  rw [he.iteratedDeriv_eq,iteratedDeriv_const_zero]

theorem upperSource_moment (hL : 10 < L) (he : ε ≤ 1/10) (p : Bump ε φ)
    (hf : ContDiff ℝ ∞ f) (hj : 0 < j) :
    (∫ z in segment L, iteratedDeriv j (upperSource φ f) z) = 0 := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  let g := iteratedDeriv i (upperSource φ f)
  have hg : ContDiff ℝ ∞ g := smooth_jet (upperSource_smooth p hf) i
  have hd := (contDiff_infty_iff_deriv.mp hg).2.continuous
  have ht : -(L/2) ≤ L/2 := by linarith
  have hi (x : ℝ) : HasDerivAt g (deriv g x) x := (hg.differentiable (by simp) x).hasDerivAt
  rw [segment,iteratedDeriv_succ,integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le ht,intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ => hi x) (hd.intervalIntegrable _ _)]
  have hh : L/2 ∉ Band.I ε := fun h => by linarith [h.2]
  have hl : -(L/2) ∉ Band.I ε := fun h => by linarith [h.1]
  unfold g
  rw [upperSource_jet_zero p f i hh,upperSource_jet_zero p f i hl,sub_zero]

theorem compact_jet_price (hf : ContDiff ℝ ∞ f) (ε : ℝ) (j : ℕ) :
    ∃ A > 0, ∀ i ≤ j, ∀ z ∈ Band.I ε, |iteratedDeriv i f z| ≤ A := by
  have h (i : ℕ) : ∃ A : ℝ, ∀ z ∈ Band.I ε, |iteratedDeriv i f z| ≤ A := by
    obtain ⟨A,hA⟩ := (show IsCompact (Band.I ε) from isCompact_Icc).exists_bound_of_continuousOn
      (smooth_jet hf i).continuous.continuousOn
    exact ⟨A,fun z hz => by simpa only [Real.norm_eq_abs] using hA z hz⟩
  choose A hA using h
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image (Finset.range (j+1)) A
    Finset.nonempty_range_add_one
  exact ⟨1+|A i|,by positivity,fun m hm z hz => (hA m z hz).trans
    ((hi m (Finset.mem_range.mpr (by omega))).trans
      ((le_abs_self _).trans (le_add_of_nonneg_left zero_le_one)))⟩

theorem source_remainder (p : Bump ε φ) (hf : ContDiff ℝ ∞ f)
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (ha : ∀ i ≤ j, ∀ z ∈ Band.I ε, |iteratedDeriv i (fun x => φ x ^ 2) z| ≤ A)
    (hb : ∀ i < j, ∀ z ∈ Band.I ε, |iteratedDeriv i f z| ≤ B) (z : ℝ) :
    |iteratedDeriv j (upperSource φ f) z - φ z^2 * iteratedDeriv j f z| ≤
      binomialCost j * A * B := by
  by_cases hz : z ∈ Band.I ε
  · exact crossJet_le (p.smooth.pow 2) hf hA hB (fun i hi => ha i hi z hz)
      (fun i hi => hb i hi z hz)
  rw [upperSource_jet_zero p f j hz,upper_support p hz,sq (0:ℝ),zero_mul,zero_mul,sub_zero,abs_zero]
  exact mul_nonneg (mul_nonneg (binomialCost_nonneg j) hA) hB

end GsqgSingular.Riesz

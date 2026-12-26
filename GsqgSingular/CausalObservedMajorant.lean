/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.CausalObservedDistribution
public import Mathlib.Analysis.Calculus.FDeriv.Measurable
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section

/-!
# An integrable spatial bound independent of time and of the moment order

The tails at the successive thresholds give one integrable majorant,
up to an additive constant of order exp(C p log² p) for large p.
In particular the estimate covers moments at every positive real order.
-/

noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology Real
namespace GsqgSingular.Causal.Observed.EndMap

open Scales

variable {b A D P p E K : ℝ} {v : Velocity} {w : Point → Point} {i j : ℕ}

def price (b : ℝ) (i : ℕ) (x : Point) : ℝ :=
  (exceptional b i).indicator (fun _ => (tube b i)⁻¹) x

def bill (b : ℝ) (x : Point) : ℝ := ∑' i, price b i x

theorem price_nonneg (b : ℝ) (i : ℕ) (x : Point) : 0 ≤ price b i x :=
  Set.indicator_nonneg (fun _ _ => (inv_pos.mpr (tube_pos b i)).le) _

theorem bill_nonneg (b : ℝ) (x : Point) : 0 ≤ bill b x :=
  tsum_nonneg fun _ => price_nonneg _ _ _

theorem summable_tube (hb : 0 < b) : Summable (tube b) :=
  summable_exp_power hb (by norm_num : (0:ℝ) < 9/10) (by norm_num : (0:ℝ) < 1/2)

theorem bill_le (hb : 0 < b) {x : Point} (hx : x ≠ 0) (hi : x ∈ exceptional b i) :
    (tube b i)⁻¹ ≤ bill b x := by
  obtain ⟨k,hk⟩ := eventually_atTop.mp
    ((summable_tube hb).tendsto_atTop_zero.eventually
      (gt_mem_nhds (show 0 < ‖x‖/4 by have := norm_pos_iff.mpr hx; positivity)))
  have hs : Summable (fun j => price b j x) := by
    apply summable_of_ne_finset_zero (s := Finset.range k)
    intro j hj
    apply Set.indicator_of_notMem
    intro h
    have h' := Terminal.box_norm h
    rw [sub_zero] at h'
    have h'' : tube b j < ‖x‖/4 := hk j (not_lt.mp (mt Finset.mem_range.mpr hj))
    linarith only [h',h'']
  have he : price b i x = (tube b i)⁻¹ := Set.indicator_of_mem hi _
  exact he.symm.le.trans (hs.le_tsum i (fun _ _ => price_nonneg _ _ _))

theorem price_integrable (b : ℝ) (i : ℕ) : Integrable (price b i) :=
  (integrableOn_const (C := (tube b i)⁻¹) (exceptional_compact b i).measure_ne_top).integrable_indicator
    (exceptional_compact b i).measurableSet

theorem price_integral (b : ℝ) (i : ℕ) :
    (∫ x, price b i x) = 64 * tube b i := by
  rw [show price b i = (exceptional b i).indicator (fun _ => (tube b i)⁻¹) from rfl,
    integral_indicator_const _ (exceptional_compact b i).measurableSet,
    exceptional_measure,smul_eq_mul,← tube_sq]
  have ht := tube_pos b i
  field_simp

theorem bill_integrable (hb : 0 < b) : Integrable (bill b) := by
  have hs : Summable (fun i => ∫ x, ‖price b i x‖) := by
    simp only [Real.norm_of_nonneg (price_nonneg _ _ _),price_integral]
    exact (summable_tube hb).mul_left 64
  have he := integral_tsum_of_summable_integral_norm (price_integrable b) hs
  have hpos : 0 < ∫ x, bill b x := by
    unfold bill
    rw [← he]
    simp only [price_integral]
    exact (mul_pos (by norm_num : (0:ℝ) < 64) (tube_pos b 0)).trans_le
      (((summable_tube hb).mul_left 64).le_tsum 0
        (fun i _ => mul_nonneg (by norm_num) (tube_pos _ _).le))
  by_contra hn
  exact hpos.ne' (integral_undef hn)

theorem strict_crossing (hb : 0 < b) (hA : 0 < A) (hD : 0 < D) {l : ℝ}
    (h : control b A D 0 < l) :
    ∃ i : ℕ, control b A D i < l ∧ l ≤ control b A D (i+1) := by
  have he : ∃ i, l ≤ control b A D (i+1) := by
    have htop := ((tendsto_rpow_atTop hD).comp (tendsto_Q hb)).const_mul_atTop hA
    obtain ⟨n,hn⟩ := eventually_atTop.mp (htop.eventually_ge_atTop l)
    exact ⟨n,hn (n+1+1) (by omega)⟩
  refine ⟨Nat.find he,?_,Nat.find_spec he⟩
  cases hi : Nat.find he with
  | zero => exact h
  | succ i =>
    have hii : i < Nat.find he := by rw [hi]; exact Nat.lt_succ_self i
    exact lt_of_not_ge (Nat.find_min he hii)

theorem cost_bounds (hb : 0 < b) (hA : 0 < A) (hD : 0 < D) :
    ∃ E > 0, ∀ᶠ i : ℕ in atTop, ∀ p : ℝ, 0 < p →
      control b A D (i+1) ^ p ≤ Real.exp (E * p * (Real.log p)^2) ∨
      control b A D (i+1) ^ p ≤ (tube b i)⁻¹ := by
  let Z := 1 + D * ((5/4:ℝ)^2)^2
  have hZ : 0 < Z := by unfold Z; positivity
  have hpow : (0:ℝ) < 2/5 := by norm_num
  have h₁ := ((Subexponential.const hb hpow hA).mul
    ((Subexponential.scale_Q hb hpow 2).rpow D)).eventually_le (by norm_num : (0:ℝ) < 1/2)
  refine ⟨4*Z,by positivity,?_⟩
  filter_upwards [h₁,(tendsto_log_Q hb).eventually_ge_atTop (Real.log A),
    (tendsto_log_L hb).eventually_ge_atTop 0] with i hi hq hl
  change Real.log A ≤ Real.log (Q b i) at hq
  change 0 ≤ Real.log (L b i) at hl
  intro p hp
  rw [Real.rpow_def_of_pos (control_pos b hA _ _)]
  rcases le_total p (L b i ^ ((1:ℝ)/2)) with h|h
  · right
    have hlog := Real.log_le_log (control_pos b hA D (i+1)) hi
    rw [Real.log_exp] at hlog
    rw [tube,← Real.exp_neg,Real.exp_le_exp]
    refine (mul_le_mul hlog h hp.le
      (by have := L_pos b i; positivity)).trans_eq ?_
    rw [mul_assoc,← Real.rpow_add (L_pos _ _)]
    norm_num
  left
  rw [Real.exp_le_exp]
  rw [log_Q] at hq
  have hc : Real.log (control b A D (i+1)) ≤ Z * (Real.log (L b i))^2 := by
    rw [control,Real.log_mul hA.ne' (Real.rpow_pos_of_pos (Q_pos _ _) _).ne',
      Real.log_rpow (Q_pos _ _),log_Q,show i+1+1 = i+2 from rfl,log_L_add]
    unfold Z
    linarith only [hq]
  have hm := Real.log_le_log (Real.rpow_pos_of_pos (L_pos _ _) _) h
  rw [Real.log_rpow (L_pos _ _)] at hm
  have hs := pow_le_pow_left₀ hl (show Real.log (L b i) ≤ 2 * Real.log p by linarith) 2
  exact ((mul_le_mul_of_nonneg_right hc hp.le).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs hZ.le) hp.le)).trans_eq (by ring)

def momentBound (b K E p : ℝ) (x : Point) : ℝ :=
  K ^ p + Real.exp (E * p * (Real.log p)^2) + bill b x

theorem momentBound_nonneg (hK : 0 < K) (b E p : ℝ) (x : Point) : 0 ≤ momentBound b K E p x :=
  add_nonneg (add_nonneg (Real.rpow_nonneg hK.le _) (Real.exp_pos _).le) (bill_nonneg _ _)

theorem momentBound_integrable (hb : 0 < b) (K E p : ℝ) : IntegrableOn (momentBound b K E p) cell :=
  (integrableOn_const (C := K ^ p + Real.exp (E * p * (Real.log p)^2))
    (show (volume : Measure Point) cell ≠ ⊤ from isCompact_Icc.measure_ne_top)).add
      (bill_integrable hb).integrableOn

theorem moments (hb : 0 < b) (h : Envelope b P v)
    (hP : 0 < P) (hv : TendstoUniformly v (v P) (𝓝[<] P)) :
    ∃ K > 0, ∃ E > 0, ∀ p : ℝ, 0 < p → ∀ t ∈ Icc 0 P, ∀ x ∈ cell, x ≠ 0 →
      ‖fderiv ℝ (v t) x‖ ^ p ≤ momentBound b K E p x := by
  obtain ⟨A,hA,D,hD,hc⟩ := closed_cost h hP hv
  obtain ⟨E,hE,ha⟩ := cost_bounds hb hA hD
  obtain ⟨k,hk⟩ := eventually_atTop.mp (hc.and ha)
  have hK := control_pos b hA D k
  refine ⟨control b A D k,hK,E,hE,?_⟩
  intro p hp t ht x hx hn
  have h₁ := Real.rpow_nonneg hK.le p
  have h₂ := (Real.exp_pos (E * p * (Real.log p)^2)).le
  have h₃ := bill_nonneg b x
  unfold momentBound
  rcases le_or_gt ‖fderiv ℝ (v t) x‖ (control b A D k) with h|h
  · exact (Real.rpow_le_rpow (norm_nonneg _) h hp.le).trans
      ((le_add_of_nonneg_right h₂).trans (le_add_of_nonneg_right h₃))
  obtain ⟨i,hi,hli⟩ := strict_crossing hb hA hD
    ((control_mono hb hA hD (Nat.zero_le k)).trans_lt h)
  have hki : k ≤ i := by
    by_contra! hlt
    exact h.not_ge (hli.trans (control_mono hb hA hD hlt))
  refine (Real.rpow_le_rpow (norm_nonneg _) hli hp.le).trans ?_
  rcases (hk i hki).2 p hp with h'|h'
  · exact h'.trans ((le_add_of_nonneg_left h₁).trans (le_add_of_nonneg_right h₃))
  have hei : x ∈ exceptional b i := by
    by_contra hn'
    exact hi.not_ge (((hk i hki).1 t ht).gradient hA x hx (outside hn'))
  exact (h'.trans (bill_le hb hn hei)).trans (le_add_of_nonneg_left (add_nonneg h₁ h₂))

end GsqgSingular.Causal.Observed.EndMap

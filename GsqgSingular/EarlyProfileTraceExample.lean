/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.EarlyProfileLayer
public import GsqgSingular.EarlyEnergyJets

@[expose] public section

/-!
# A nonzero perturbation of the terminal trace

The narrow terminal pulse is separated from the support of the main
strip. It has an arbitrary amplitude between zero and one. The same
trace obeys the estimates at every fixed differentiation order, with
a constant independent of the amplitude.
-/

noncomputable section
open Set Filter
open scoped ContDiff

namespace GsqgSingular.EarlyProfile.Example
open PV.Convolution (taper taper_smooth taper_one taper_zero taper_mem taper_even)
open GlobalEnergy (SupBound jet words mem_words)

def base (y : ℝ) := taper (y^6)
def pulse (x : Point) := taper x.1 * taper (16 * (x.2^2 - (17/16)^2))
def terminal (a : ℝ) := layer base + a • pulse

theorem base_smooth : ContDiff ℝ ∞ base :=
  taper_smooth.comp (contDiff_id.pow 6)

theorem base_even (x : Point) : layer base (-x) = layer base x := by
  simp only [layer,base,Prod.snd_neg]
  congr 1
  ring

theorem base_one {y : ℝ} (hy : |y| ≤ 86/100) : base y = 1 := by
  apply taper_one
  rw [Real.norm_eq_abs,abs_pow]
  exact (pow_le_pow_left₀ (abs_nonneg _) hy _).trans (by norm_num)

theorem base_zero {y : ℝ} (hy : 1 ≤ |y|) : base y = 0 := by
  apply taper_zero
  rw [Real.norm_eq_abs,abs_pow]
  exact one_le_pow₀ hy

theorem base_compact : HasCompactSupport base := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -1) (b := 1)) ?_
  exact fun _ h => abs_le.mp (le_of_not_gt fun ht => h (base_zero ht.le))

theorem pulse_smooth : ContDiff ℝ ∞ pulse :=
  (taper_smooth.comp contDiff_fst).mul (taper_smooth.comp
    (contDiff_const.mul ((contDiff_snd.pow 2).sub contDiff_const)))

theorem pulse_left {x : Point} (hx : 1 ≤ |x.1|) : pulse x = 0 := by
  rw [pulse,taper_zero (t := x.1) (by rw [Real.norm_eq_abs]; exact hx),zero_mul]

theorem pulse_high {x : Point} (hy : 114/100 ≤ |x.2|) : pulse x = 0 := by
  unfold pulse
  apply mul_eq_zero_of_right
  apply taper_zero
  rw [Real.norm_eq_abs]
  have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 114/100) hy 2
  rw [sq_abs] at h
  refine le_trans ?_ (le_abs_self _)
  linarith only [h]

theorem pulse_low {x : Point} (hy : |x.2| ≤ 1) : pulse x = 0 := by
  unfold pulse
  apply mul_eq_zero_of_right
  apply taper_zero
  rw [Real.norm_eq_abs]
  have h := pow_le_pow_left₀ (abs_nonneg _) hy 2
  rw [sq_abs] at h
  refine le_trans ?_ (neg_le_abs _)
  linarith only [h]

theorem pulse_compact : HasCompactSupport pulse := by
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0 : Point) 2) ?_
  intro x hx
  rw [Metric.mem_closedBall,dist_zero_right,Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]
  exact max_le (le_of_not_gt fun h => hx (pulse_left (by linarith)))
    (le_of_not_gt fun h => hx (pulse_high (by linarith)))

theorem pulse_mem (x : Point) : pulse x ∈ Icc 0 1 :=
  ⟨mul_nonneg (taper_mem _).1 (taper_mem _).1,
    (mul_le_of_le_one_left (taper_mem _).1 (taper_mem _).2).trans (taper_mem _).2⟩

theorem pulse_even (x : Point) : pulse (-x) = pulse x := by
  simp [pulse,taper_even]

theorem terminal_smooth (a : ℝ) : ContDiff ℝ ∞ (terminal a) :=
  (base_smooth.comp contDiff_snd).add ((contDiff_const (c := a)).smul pulse_smooth)

theorem terminal_even (a : ℝ) (x : Point) : terminal a (-x) = terminal a x := by
  simp only [terminal,Pi.add_apply,Pi.smul_apply,base_even,pulse_even]

theorem terminal_match (a : ℝ) {x : Point} (hx : 1 ≤ |x.1|) :
    terminal a x = layer base x := by
  simp [terminal,pulse_left hx]

theorem terminal_one (a : ℝ) {x : Point} (hy : |x.2| ≤ 86/100) : terminal a x = 1 := by
  simp [terminal,layer,base_one hy,pulse_low (x := x) (by linarith)]

theorem terminal_zero (a : ℝ) {x : Point} (hy : 114/100 ≤ |x.2|) : terminal a x = 0 := by
  simp [terminal,layer,base_zero (y := x.2) (by linarith),pulse_high hy]

theorem terminal_mem {a : ℝ} (ha : a ∈ Icc (0:ℝ) 1) (x : Point) :
    terminal a x ∈ Icc 0 1 := by
  rcases le_total |x.2| 1 with hx | hx
  · rw [terminal,Pi.add_apply,Pi.smul_apply,pulse_low hx,smul_zero,add_zero]
    exact taper_mem _
  rw [terminal,Pi.add_apply,layer,base_zero hx,zero_add,Pi.smul_apply,smul_eq_mul]
  exact ⟨mul_nonneg ha.1 (pulse_mem _).1,
    (mul_le_of_le_one_left (pulse_mem _).1 ha.2).trans (pulse_mem _).2⟩

theorem terminal_value (a : ℝ) : (terminal a - layer base) (0,17/16) = a := by
  have h : taper 0 = 1 := taper_one (by norm_num)
  simp [terminal,pulse,h]

theorem pulse_bound (m : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ SupBound 1 m pulse C := by
  have hp : ContDiff ℝ m pulse := pulse_smooth.of_le (by simp)
  have h (w : ↥(words m)) : ∃ A : ℝ, ∀ x, |jet 1 w.1 pulse x| ≤ |A| := by
    have hc := EarlyEnergy.jet_cont hp (mem_words.mp w.2)
    have hs : IsCompact (tsupport (jet 1 w.1 pulse)) :=
      EarlyEnergy.jet_compact pulse_compact _
    obtain ⟨A,hA⟩ := hs.exists_bound_of_continuousOn hc.continuousOn
    refine ⟨A,fun x => ?_⟩
    by_cases hx : jet 1 w.1 pulse x = 0
    · rw [hx,abs_zero]
      exact abs_nonneg _
    rw [← Real.norm_eq_abs]
    exact (hA x (subset_tsupport _ hx)).trans (le_abs_self _)
  choose A hA using h
  refine ⟨∑ w, |A w|,Finset.sum_nonneg (fun _ _ => abs_nonneg _),?_⟩
  intro w hw x
  let i : ↥(words m) := ⟨w,mem_words.mpr hw⟩
  exact (hA i x).trans (Finset.single_le_sum (f := fun j => |A j|)
    (fun j _ => abs_nonneg _) (Finset.mem_univ i))

theorem terminal_bound (m : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ a ∈ Icc (0:ℝ) 1,
      SupBound 1 m (terminal a - layer base) (a*C) ∧ SupBound 1 m (terminal a) C := by
  obtain ⟨A,hA,ha⟩ := layer_bound base_smooth base_compact m
  obtain ⟨B,hB,hb⟩ := pulse_bound m
  have hp : ContDiff ℝ m pulse := pulse_smooth.of_le (by simp)
  have hf : ContDiff ℝ m (layer base) := (base_smooth.comp contDiff_snd).of_le (by simp)
  refine ⟨A+B,by linarith,fun a h => ⟨?_,?_⟩⟩
  · rw [terminal,add_sub_cancel_left]
    intro w hw x
    rw [EarlyEnergy.jet_smul hp hw,Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_nonneg h.1]
    exact mul_le_mul_of_nonneg_left ((hb w hw x).trans (by linarith)) h.1
  intro w hw x
  have hap : ContDiff ℝ m (a • pulse) := (contDiff_const (c := a)).smul hp
  rw [terminal,EarlyEnergy.jet_add hf hap hw,EarlyEnergy.jet_smul hp hw,
    Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  refine (abs_add_le _ _).trans (add_le_add (ha w hw _) ?_)
  rw [abs_mul,abs_of_nonneg h.1]
  exact (mul_le_of_le_one_left (abs_nonneg _) h.2).trans (hb w hw x)

end GsqgSingular.EarlyProfile.Example

/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.CausalObservedSharpTail
public import GsqgSingular.CausalObservedCirculation

@[expose] public section

/-!
# Circulation at the terminal width of a strip
-/

noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology Real ContDiff
namespace GsqgSingular.Causal.Observed.EndMap.Sharp

open Scales Terminal LayerScale SmoothStability SmoothLimit StripLimit

variable {α b first c C c' C' r R A D t P : ℝ} {g : Rows} {q : Profile}
  {u : ℕ → Velocity} {θ : ℕ → Path} {f : ℕ → Smooth}
  {p : Smooth} {χ : Path} {v : Velocity} {φ : ℕ → ℕ} {i j n : ℕ}

theorem large_radius (hb : 0 < b) (hc : 0 < c) (C : ℝ) :
    ∀ᶠ i in atTop, coreRadius b c (i+1) ≤ coreRadius b C i ∧
      tube b (i+1) ≤ coreRadius b C i := by
  have h := (Subexponential.exp_power hb (by norm_num : (1:ℝ) < 5/4) C).eventually_le hc
  have h' := (Subexponential.exp_power hb (by norm_num : (1:ℝ) < (5/4)*(9/10)) C).eventually_le
    (by norm_num : (0:ℝ) < 1/2)
  filter_upwards [h,h'] with i hi hi'
  rw [Real.rpow_one, Real.exp_le_exp] at hi hi'
  rw [coreRadius,coreRadius,tube,L_succ,← Real.rpow_mul (L_pos _ _).le,
    Real.exp_le_exp,Real.exp_le_exp]
  constructor <;> linarith only [hi,hi']

theorem low_radius (hb : 0 < b) (C first : ℝ) :
    ∀ᶠ i in atTop, 48 * coreRadius b (C+1) i ≤ floorWidth b first C (i+1) := by
  have h := ((Subexponential.const hb zero_lt_one (by norm_num : (0:ℝ) < 96)).div
    (Subexponential.scale_w hb 0 (by norm_num))).eventually_le zero_lt_one
  filter_upwards [h] with i hi
  rw [Real.rpow_one,one_mul,Nat.add_zero,div_le_iff₀ (w_pos _ _)] at hi
  have he : coreRadius b (C+1) i * Real.exp (C*L b i) = (Real.exp (L b i))⁻¹ := by
    rw [coreRadius,← Real.exp_add,show -(C+1)*L b i + C*L b i = -(L b i) by ring, Real.exp_neg]
  rw [floorWidth,le_div_iff₀ (mul_pos zero_lt_two (Real.exp_pos _))]
  calc
    _ = 96 * (coreRadius b (C+1) i * Real.exp (C*L b i)) := by ring
    _ ≤ _ := by
      rw [he,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _),mul_comm (w b i)]
      exact hi

theorem square_inside (hb : 0 < b) (hf : 0 < first) (hC : 0 < C)
    (hg : ∀ n, Growth b c C n (g n)) :
    ∀ᶠ i in atTop, ∀ n, i+1 ≤ n → ∀ j ≤ i+1, ∀ t ∈ Icc 0 (T b),
      ∀ x ∈ square (coreRadius b (C+1) i),
        PV.radius x ≤ ((1/2:ℝ)/2) * width b first (g n) j t := by
  filter_upwards [low_radius hb C first,(core_limit hb (show 0 < C+1 by positivity)).eventually
    (gt_mem_nhds (show 0 < first/48 by positivity))] with i hi hi'
  intro n hn j hj t ht x hx
  have hm : 48 * coreRadius b (C+1) i ≤ floorWidth b first C j := by
    cases j with
    | zero =>
      rw [floorWidth]
      linarith only [show coreRadius b (C+1) i < first/48 from hi']
    | succ j =>
      have hj' := Nat.le_of_succ_le_succ hj
      refine hi.trans ?_
      rw [floorWidth,floorWidth]
      exact div_le_div₀ (w_pos _ _).le ((w_strictAnti hb).antitone hj')
        (mul_pos zero_lt_two (Real.exp_pos _))
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
          ((L_strictMono hb).monotone hj') hC.le)) zero_le_two)
  have h := hm.trans (width_ge (hg n) (hj.trans hn) ht)
  linarith only [h,(square_norm (core_pos b (C+1) i) hx).2,PV.Convolution.radius_le_twice x]

theorem older_curl (ha : 1 < α) (hu : α < 2) (hb : 0 < b) (hf : 0 < first)
    (hC : 0 < C) (hC' : 0 < C') (hA : 0 < A)
    (he : Expansion (T b) (amplitudes α b first g) q θ)
    (hg : ∀ n, Growth b c' C' n (g n)) (hw : ∀ n, EndStretch b c C A n (g n))
    (hq : Geometry b first (1/2) 3 g q) :
    ∃ κ > 0, ∀ᶠ i in atTop, ∀ᶠ t in 𝓝[<] (T b), ∀ n, i+1 ≤ n →
      ∀ x ∈ square (coreRadius b (C'+1) i), κ * H b (i+1) ≤
        rotation (old α (amplitudes α b first g) q n (i+1) t) x := by
  let Z := areaConstant α ((1/2)/2) (3+(1/2)/2)
  have hZ : 0 < Z := areaConstant_pos ha hu (by norm_num) (by norm_num)
  obtain ⟨k,hk⟩ := large_enough hb hA
  refine ⟨Z * (Real.exp (-C)) ^ α,mul_pos hZ (Real.rpow_pos_of_pos (Real.exp_pos _) _),?_⟩
  filter_upwards [square_inside hb hf hC' hg,eventually_ge_atTop k] with i hi hk'
  have h₀ : T b - window b 39 i < T b := sub_lt_self _ (window_pos _ _ _)
  filter_upwards [Ico_mem_nhdsLT (T_pos b),Ioo_mem_nhdsLT h₀] with t ht hwin
  intro n hn x hx
  have ht' := Ico_subset_Icc_self ht
  have hlow (j) (hj : j ≤ i+1) :=
    (contribution_at ha hu hf (by norm_num : (0:ℝ) < 1/2) (by norm_num : (0:ℝ) < 3)
      he hg hq (hj.trans hn) ht' (hi n hn j hj t ht' x hx)).1
  have hτ : T b - t ∈ Icc 0 (T b) :=
    ⟨sub_nonneg.mpr ht.2.le,sub_le_self _ ht.1⟩
  have hr := rate_on (zero_lt_one.trans ha) hC (hg n) (hw n) (Nat.le_of_succ_le hn) hτ
    (hk i hk') (by linarith only [hwin.1])
  rw [sub_sub_cancel] at hr
  rw [rotation_old ha hu.le he hn ht',mul_assoc]
  refine ((mul_le_mul_of_nonneg_left hr hZ.le).trans (hlow _ le_rfl)).trans ?_
  refine Finset.single_le_sum
    (f := fun j => amplitudes α b first g n j * fractional α (q n j t) x) ?_
    (Finset.mem_range.mpr (Nat.lt_succ_self (i+1)))
  intro j hj
  have hj' := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  refine le_trans ?_ (hlow j hj')
  apply mul_nonneg hZ.le
  cases j with
  | zero => exact zero_le_one
  | succ j =>
    have hjn : j ≤ n := by omega
    exact mul_nonneg (H_pos _ _).le (Real.rpow_nonneg
      (div_nonneg ((hg n).pos hjn ht').le
        ((hg n).pos hjn (right_mem_Icc.mpr (T_pos _).le)).le) _)

theorem average_row (ha : 1 < α) (hu : α < 2) (hb : 0 < b) (hf : 0 < first)
    (hC : 0 < C) (hc' : 0 < c') (hC' : 0 < C') (hA : 0 < A)
    (hs : ∀ n, Solves α (f n).val (T b) (θ n) (u n))
    (he : Expansion (T b) (amplitudes α b first g) q θ)
    (hg : ∀ n, Growth b c' C' n (g n)) (hw : ∀ n, EndStretch b c C A n (g n))
    (hq : Geometry b first (1/2) 3 g q)
    (hj : ∀ m ≤ 2, ScaledJets b first g q (Icc 0 (T b)) m) :
    ∃ κ > 0, ∀ᶠ i in atTop, ∀ᶠ t in 𝓝[<] (T b), ∀ n, i+1 ≤ n →
      κ * H b (i+1) * coreRadius b (C'+1) i ^ 2 ≤
        ∫ x in square (coreRadius b (C'+1) i), rotation (u n t) x := by
  obtain ⟨J,hJ,hj'⟩ := tail_gain ha hu hb hf hc' hs he hg hj
  obtain ⟨κ,hκ,h⟩ := older_curl ha hu hb hf hC hC' hA he hg hw hq
  refine ⟨κ/2,half_pos hκ,?_⟩
  have hlim := ((tendsto_H hb).const_mul_atTop hκ).comp (tendsto_add_atTop_nat 1)
  filter_upwards [h,hlim.eventually_ge_atTop (8*J),large_radius hb hc' (C'+1)] with i hi hbig hlarge
  filter_upwards [hi,Ico_mem_nhdsLT (T_pos b)] with t ht ht'
  intro n hn
  have htv := Ico_subset_Icc_self ht'
  have htail (x) := (hj' n (i+1) hn t htv x).trans (mul_le_mul_of_nonneg_left hlarge.1 hJ.le)
  refine le_trans ?_ (old_to_full (core_pos _ _ _) (EnergyUnique.velocity_slice (hs n) htv)
    (old_regular hu.le he hn htv) htail (ht n hn))
  exact mul_le_mul_of_nonneg_right
    (by linarith only [show 8*J ≤ κ*H b (i+1) from hbig]) (sq_nonneg _)

end GsqgSingular.Causal.Observed.EndMap.Sharp

/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.CausalObservedDeep

@[expose] public section

/-!
# A positive average of minus curl on each observation square
-/

noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology Real ContDiff
namespace GsqgSingular.Causal.Observed.EndMap

open Scales Terminal LayerScale SmoothStability SmoothLimit StripLimit

variable {α b first c C c' C' r R A D t P : ℝ} {g : Rows} {q : Profile}
  {u : ℕ → Velocity} {θ : ℕ → Path} {f : ℕ → Smooth}
  {p : Smooth} {χ : Path} {v : Velocity} {φ : ℕ → ℕ} {i j n : ℕ}

theorem rotation_old (ha : 1 < α) (hu : α ≤ 2)
    {a : Amplitude} (he : Expansion (T b) a q θ)
    (hi : i ≤ n) (ht : t ∈ Icc 0 (T b)) (x : Point) :
    rotation (old α a q n i t) x =
      ∑ j ∈ Finset.range (i+1), a n j * fractional α (q n j t) x := by
  let v := fun j => Synthesis.velocity α (q n j t)
  have hq (j) (hj : j ∈ Finset.range (i+1)) :=
    he.1 n j ((Nat.le_of_lt_succ (Finset.mem_range.mp hj)).trans hi) t ht
  have hd (j) (hj : j ∈ Finset.range (i+1)) : DifferentiableAt ℝ (v j) x :=
    (Synthesis.velocity_smooth hu (hq j hj)).differentiable (by simp) _
  have hs : ∀ j ∈ Finset.range (i+1), DifferentiableAt ℝ (a n j • v j) x :=
    fun j hj => (hd j hj).const_smul _
  let Z : MovingFrame.Mat →+ ℝ :=
    { toFun := Shear.curl, map_zero' := by simp [Shear.curl], map_add' := Shear.curl_add }
  change Z (fderiv ℝ (fun y => ∑ j ∈ Finset.range (i+1), (a n j • v j) y) x) = _
  rw [fderiv_fun_sum hs,map_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [fderiv_const_smul (hd j hj),fractional_eq_rotation ha hu (hq j hj)
    (Synthesis.velocity_smooth hu (hq j hj)).continuous (Synthesis.velocity_periodic _ _)
      (Synthesis.velocity_law hu (hq j hj))]
  exact Shear.curl_smul _ _

theorem old_lower (ha : 1 < α) (hu : α < 2) (hb : 0 < b) (hf : 0 < first)
    (hC : 0 < C) (hC' : 0 < C') (hA : 0 < A)
    (he : Expansion (T b) (amplitudes α b first g) q θ)
    (hg : ∀ n, Growth b c' C' n (g n)) (hw : ∀ n, EndStretch b c C A n (g n))
    (hq : Geometry b first (1/2) 3 g q) :
    ∃ κ > 0, ∀ᶠ i in atTop, ∀ᶠ t in 𝓝[<] (T b), ∀ n, i ≤ n →
      ∀ x ∈ square (tube b i), κ * H b i ≤
        rotation (old α (amplitudes α b first g) q n i t) x := by
  let Z := areaConstant α ((1/2)/2) (3+(1/2)/2)
  have hZ : 0 < Z := areaConstant_pos ha hu (by norm_num) (by norm_num)
  obtain ⟨k,hk⟩ := large_enough hb hA
  refine ⟨Z * (Real.exp (-C)) ^ α,mul_pos hZ (Real.rpow_pos_of_pos (Real.exp_pos _) _),?_⟩
  filter_upwards [square_plateau hb hf hC' hg,eventually_ge_atTop (k+1)] with i hi hk'
  obtain ⟨l,rfl⟩ : ∃ l, i = l+1 := ⟨i-1,by omega⟩
  have h₀ : T b - window b 39 l < T b := sub_lt_self _ (window_pos _ _ _)
  filter_upwards [Ico_mem_nhdsLT (T_pos b),Ioo_mem_nhdsLT h₀] with t ht hwin
  intro n hn x hx
  have ht' := Ico_subset_Icc_self ht
  have hlow (j) (hj : j ≤ l+1) :=
    (contribution_at ha hu hf (by norm_num : (0:ℝ) < 1/2) (by norm_num : (0:ℝ) < 3)
      he hg hq (hj.trans hn) ht' (hi n hn j hj t ht' x hx)).1
  have hτ : T b - t ∈ Icc 0 (T b) :=
    ⟨sub_nonneg.mpr ht.2.le,sub_le_self _ ht.1⟩
  have hr := rate_on (zero_lt_one.trans ha) hC (hg n) (hw n) (Nat.le_of_succ_le hn) hτ
    (hk l (by omega)) (by linarith only [hwin.1])
  rw [sub_sub_cancel] at hr
  rw [rotation_old ha hu.le he hn ht',mul_assoc]
  refine ((mul_le_mul_of_nonneg_left hr hZ.le).trans (hlow _ le_rfl)).trans ?_
  refine Finset.single_le_sum
    (f := fun j => amplitudes α b first g n j * fractional α (q n j t) x) ?_
    (Finset.mem_range.mpr (Nat.lt_succ_self (l+1)))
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


theorem old_to_full {r J Z : ℝ} {v w : Point → Point}
    (hr : 0 < r) (hv : ContDiff ℝ 1 v) (hw : ContDiff ℝ 1 w)
    (h : ∀ x, ‖v x - w x‖ ≤ J*r) (hZ : ∀ x ∈ square r, Z ≤ rotation w x) :
    (Z - 4*J) * r^2 ≤ ∫ x in square r, rotation v x := by
  have hi : IntegrableOn (rotation v) (square r) := (rotation_continuous hv).continuousOn.integrableOn_compact (square_compact r)
  have hj : IntegrableOn (rotation w) (square r) := (rotation_continuous hw).continuousOn.integrableOn_compact (square_compact r)
  have e : rotation (v-w) = fun y => rotation v y - rotation w y := by
    funext y
    change Shear.curl (fderiv ℝ (v-w) y) = _
    rw [fderiv_sub (hv.differentiable one_ne_zero y) (hw.differentiable one_ne_zero y)]
    exact Shear.curl_sub _ _
  have hc := circulation (w := v-w) hr (hv.sub hw) (A := J*r) h
  rw [e,integral_sub hi hj] at hc
  have hm := setIntegral_mono_on
    (integrableOn_const (C := Z) (square_compact r).measure_ne_top) hj
      (square_compact r).measurableSet hZ
  rw [setIntegral_const,square_area hr,smul_eq_mul] at hm
  linarith only [hm,(abs_le.mp hc).1]

theorem average_finite (ha : 1 < α) (hu : α < 2) (hb : 0 < b) (hf : 0 < first)
    (hC : 0 < C) (hC' : 0 < C') (hA : 0 < A)
    (hs : ∀ n, Solves α (f n).val (T b) (θ n) (u n))
    (he : Expansion (T b) (amplitudes α b first g) q θ)
    (hg : ∀ n, Growth b c' C' n (g n)) (hw : ∀ n, EndStretch b c C A n (g n))
    (hq : Geometry b first (1/2) 3 g q)
    (hj : ∀ m ≤ 2, ScaledJets b first g q (Icc 0 (T b)) m) :
    ∃ κ > 0, ∀ᶠ i in atTop, ∀ᶠ t in 𝓝[<] (T b), ∀ n, i ≤ n →
      κ * H b i * tube b i ^ 2 ≤ ∫ x in square (tube b i), rotation (u n t) x := by
  obtain ⟨J,_,hJ⟩ := tail_velocity ha hu hb hf hs he hg hj
  obtain ⟨κ,hκ,h⟩ := old_lower ha hu hb hf hC hC' hA he hg hw hq
  refine ⟨κ/2,half_pos hκ,?_⟩
  filter_upwards [h,((tendsto_H hb).const_mul_atTop hκ).eventually_ge_atTop (8*J)] with i hi hbig
  filter_upwards [hi,Ico_mem_nhdsLT (T_pos b)] with t ht ht'
  intro n hn
  have htv := Ico_subset_Icc_self ht'
  refine le_trans ?_ (old_to_full (tube_pos _ _) (EnergyUnique.velocity_slice (hs n) htv)
    (old_regular hu.le he hn htv) (hJ n i hn t ht') (ht n hn))
  exact mul_le_mul_of_nonneg_right (by linarith only [hbig]) (sq_nonneg _)

end GsqgSingular.Causal.Observed.EndMap

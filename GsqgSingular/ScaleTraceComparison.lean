/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.ScaleTracePower

@[expose] public section

/-!
# Uniform comparison of minus curl at two times

The same constant works for all finite stages and for the limiting
maximal trajectory. Only the length ratio and the two geometric bounds
enter this comparison. The terminal strain estimate is unnecessary.
-/

noncomputable section
open Set Filter
open scoped Topology
namespace GsqgSingular.StripLimit.ScaleTrace
open SmoothStability SmoothLimit Terminal Scales LayerScale

variable {α b c C first R ρ P s t : ℝ} {g : Rows} {q : Profile} {θ : ℕ → Path}
variable {u : ℕ → Velocity} {f : ℕ → Smooth} {p : Smooth} {φ : ℕ → ℕ}
variable {χ : Path} {v : Velocity} {n i : ℕ}

/-- Only the sum, not the individual summands, is passed to the limit. -/
theorem total_limit (ha : 1 < α) (hu : α < 2)
    (hs : ∀ n, Solves α (f n).val (T b) (θ n) (u n))
    (he : Expansion (T b) (amplitudes α b first g) q θ)
    (hc : Tendsto (f ∘ φ) atTop (𝓝 p)) (hm : Maximal α (center p.val) χ v)
    (hl : lifetime α (center p.val) = ENNReal.ofReal (T b)) (ht : t ∈ Ico 0 (T b)) :
    Tendsto (fun n => ∑ j ∈ Finset.range (φ n+1),
      amplitudes α b first g (φ n) j * Z α (q (φ n) j t)) atTop (𝓝 (rotation (v t) 0)) := by
  have ht' := Ico_subset_Icc_self ht
  obtain ⟨s,hts,hsT⟩ := exists_between ht.2
  have hsol := hm.solves s (ht.1.trans_lt hts)
    (((ENNReal.ofReal_lt_ofReal_iff (T_pos b)).mpr hsT).trans_eq hl.symm)
  have htt : t ∈ Icc 0 s := ⟨ht.1,hts.le⟩
  have hvc : Continuous (v t) :=
    (TorusFlow.of_solves hsol).continuous.comp_continuous (f := fun x => (t,x))
      (continuous_const.prodMk continuous_id) (fun _ => ⟨htt,trivial⟩)
  have hrot : Z α (χ t) = rotation (v t) 0 :=
    Z_eq_rotation ha hu.le (Lifetime.slice hsol htt) hvc (hsol.law _ htt)
  rw [← hrot]
  exact (Z_limit ha hu.le hs hc hm hl ht).congr' (Eventually.of_forall fun n =>
    he.Z_sum ha hu (φ n) ht' (Lifetime.slice (hs (φ n)) ht'))

private theorem rate_comparison (ha : 0 < α) (hg : Growth b c C n (g n)) (hi : i ≤ n)
    (hs : s ∈ Icc 0 (T b)) (ht : t ∈ Icc 0 (T b)) (hst : s ≤ t) :
    rate α b (g n) i s ≤ (2:ℝ)^α * rate α b (g n) i t := by
  cases i with
  | zero =>
    rw [rate,rate,mul_one]
    exact Real.one_le_rpow (by norm_num) ha.le
  | succ i =>
    have hi' := (Nat.le_succ i).trans hi
    have hT := hg.pos hi' (right_mem_Icc.mpr (T_pos b).le)
    have h := div_le_div_of_nonneg_right (hg.ratio i hi' s t hs.1 hst ht.2) hT.le
    rw [mul_div_assoc] at h
    have hx := Real.rpow_le_rpow (div_pos (hg.pos hi' hs) hT).le h ha.le
    rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) (div_pos (hg.pos hi' ht) hT).le] at hx
    rw [rate,rate,mul_left_comm ((2:ℝ)^α)]
    exact mul_le_mul_of_nonneg_left hx (H_pos _ _).le

theorem actual_comparison (ha : 1 < α) (hu : α < 2)
    (hf : 0 < first) (hρ : 0 < ρ) (hR : 0 < R)
    (hs : ∀ n, Solves α (f n).val (T b) (θ n) (u n))
    (he : Expansion (T b) (amplitudes α b first g) q θ)
    (hg : ∀ n, Growth b c C n (g n)) (hq : Geometry b first ρ R g q)
    (hc : Tendsto (f ∘ φ) atTop (𝓝 p)) (hm : Maximal α (center p.val) χ v)
    (hl : lifetime α (center p.val) = ENNReal.ofReal (T b)) (hP : 0 < P) :
    let w : Velocity := fun t => (T b / P) • v (T b / P * t)
    ∀ s ∈ Ico 0 P, ∀ t ∈ Ico 0 P, s ≤ t →
      T b / P * areaConstant α ρ R ≤ rotation (w s) 0 ∧
      areaConstant α ρ R * rotation (w s) 0 ≤
        plateauConstant α ρ * (2:ℝ)^α * rotation (w t) 0 := by
  let a := T b / P
  have ha' : 0 < a := div_pos (T_pos b) hP
  have hmap : MapsTo (a * ·) (Ico 0 P) (Ico 0 (T b)) := fun x hx =>
    ⟨mul_nonneg ha'.le hx.1,(mul_lt_mul_of_pos_left hx.2 ha').trans_eq
      (div_mul_cancel₀ _ hP.ne')⟩
  have hrot (x : ℝ) : rotation (a • v (a*x)) 0 = a * rotation (v (a*x)) 0 := by
    rw [rotation,rotation,fderiv_const_smul_field,mul_sub]
    rfl
  let A := areaConstant α ρ R
  let K := plateauConstant α ρ
  have hA : 0 < A := areaConstant_pos ha hu hρ hR
  have hK : 0 < K := plateauConstant_pos ha hu hρ
  intro w s hs' t ht' hst
  have h₁ := total_limit ha hu hs he hc hm hl (hmap hs')
  have h₂ := total_limit ha hu hs he hc hm hl (hmap ht')
  have h₃ := Ico_subset_Icc_self (hmap hs')
  have h₄ := Ico_subset_Icc_self (hmap ht')
  change a * A ≤ rotation (a • v (a*s)) 0 ∧
    A * rotation (a • v (a*s)) 0 ≤ K * (2:ℝ)^α * rotation (a • v (a*t)) 0
  rw [hrot,hrot,mul_left_comm A a, mul_left_comm (K * (2:ℝ)^α) a]
  constructor
  · refine mul_le_mul_of_nonneg_left (ge_of_tendsto h₁ (Eventually.of_forall fun n => ?_)) ha'.le
    have hh := (contribution_bounds ha hu hf hρ hR he hg hq (Nat.zero_le (φ n)) h₃).2.1
    rw [rate,mul_one] at hh
    refine hh.trans ?_
    exact Finset.single_le_sum (f := fun j =>
      amplitudes α b first g (φ n) j * Z α (q (φ n) j (a*s))) (fun j hj =>
        (contribution_bounds ha hu hf hρ hR he hg hq (Nat.le_of_lt_succ (Finset.mem_range.mp hj)) h₃).1)
      (Finset.mem_range.mpr (Nat.zero_lt_succ _))
  · refine mul_le_mul_of_nonneg_left (le_of_tendsto_of_tendsto' (h₁.const_mul A)
      (h₂.const_mul (K * (2:ℝ)^α)) fun n => ?_) ha'.le
    rw [Finset.mul_sum,Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi => ?_
    have hi' := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    have h₅ := (contribution_bounds ha hu hf hρ hR he hg hq hi' h₃).2.2
    have h₆ := (contribution_bounds ha hu hf hρ hR he hg hq hi' h₄).2.1
    have h₇ := rate_comparison (g := g) (zero_lt_one.trans ha) (hg (φ n)) hi' h₃ h₄
      (mul_le_mul_of_nonneg_left hst ha'.le)
    refine (mul_le_mul_of_nonneg_left h₅ hA.le).trans ?_
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₇ hK.le) hA.le).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h₆
      (mul_nonneg hK.le (Real.rpow_nonneg (by norm_num : (0:ℝ) ≤ 2) α)))
    unfold A K
    exact le_of_eq (by ring)

end GsqgSingular.StripLimit.ScaleTrace

/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.ScaleTraceLog

@[expose] public section

/-!
# Secondary logarithmic order on the actual velocity

On a window of length A Lᵟ L³⁹ / H the integrated growth is at least
a constant times Lᵟ. The resulting exponential tail is summable for
every positive fixed δ. This realizes all the upper samples without
selecting an infinite row of layer profiles.
-/

noncomputable section
open Set Filter Real
open scoped Topology
namespace GsqgSingular.StripLimit.ScaleTrace
open SmoothStability SmoothLimit Terminal Scales LayerScale

variable {α b c C c' C' A τ δ : ℝ} {i n : ℕ}

theorem rate_off_power {g : Lengths} (ha : 0 < α) (hb : 0 < b) (hA : 0 < A)
    (hδ : δ ≤ 1) (hg : Growth b c' C' n g) (he : EndStretch b c C A n g)
    (hi : i ≤ n) (ht : τ ∈ Icc 0 (T b)) (hτ : A * window b (39+δ) i ≤ τ) :
    rate α b g (i+1) (T b - τ) ≤
      (2:ℝ) ^ α * (H b (i+1) * exp (-(α*c*A) * L b i ^ δ)) := by
  let s := A * window b (39+δ) i
  have hs : s ∈ Icc 0 (T b) := ⟨(mul_pos hA (window_pos _ _ _)).le,hτ.trans ht.2⟩
  have h₀ := hg.pos hi (show T b - τ ∈ Icc 0 (T b) from
    ⟨sub_nonneg.mpr ht.2,sub_le_self _ ht.1⟩)
  have h₁ := hg.pos hi (right_mem_Icc.mpr (T_pos _).le)
  have h₂ := hg.pos hi (show T b - s ∈ Icc 0 (T b) from
    ⟨sub_nonneg.mpr hs.2,sub_le_self _ hs.1⟩)
  have he' : s ≤ A * window b 40 i :=
    mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le (one_lt_L hb i).le
        (show (39:ℝ)+δ ≤ 40 by linarith)) (H_pos _ _).le) hA.le
  have h₃ := (he i hi s hs he').1
  have hs' : s / window b 39 i = A * L b i ^ δ := by
    have hw : window b (39+δ) i = L b i ^ δ * window b 39 i := by
      rw [window, window, Real.rpow_add (L_pos _ _)]
      ring
    rw [show s = A * window b (39+δ) i from rfl, hw, ← mul_assoc,
      mul_div_cancel_right₀ _ (window_pos _ _ _).ne']
  rw [hs'] at h₃
  have h₄ : g i (T b - s) / g i (T b) ≤ exp (-(c*A) * L b i ^ δ) := by
    rw [← exp_log (div_pos h₂ h₁), Real.log_div h₂.ne' h₁.ne', exp_le_exp]
    linarith only [h₃]
  have h₅ := hg.ratio i hi (T b-τ) (T b-s) (sub_nonneg.mpr ht.2)
    (sub_le_sub_left hτ _) (sub_le_self _ hs.1)
  have h₆ : g i (T b-τ) / g i (T b) ≤ 2 * exp (-(c*A) * L b i ^ δ) := by
    refine (div_le_div_of_nonneg_right h₅ h₁.le).trans ?_
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left h₄ (by norm_num)
  rw [rate]
  refine (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (div_pos h₀ h₁).le h₆ ha.le) (H_pos _ _).le).trans_eq ?_
  rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) (exp_pos _).le,
    Real.rpow_def_of_pos (exp_pos _), log_exp,
    show -(c*A) * L b i ^ δ * α = -(α*c*A) * L b i ^ δ by ring]
  ring

theorem finite_head_tail {K : ℝ} {F G : ℕ → ℝ} (hb : 1 ≤ b)
    (hK : 0 ≤ K) (hG : Summable G) (hG₀ : ∀ j, 0 ≤ G j)
    (hin : i ≤ n) (hh : ∀ j ≤ i, F j ≤ K * H b j)
    (ht : ∀ j, i ≤ j → j+1 ≤ n → F (j+1) ≤ K * G j) :
    ∑ j ∈ Finset.range (n+1), F j ≤ K * (2 + ∑' j, G j) * H b i := by
  have h₁ : ∑ j ∈ Finset.range (i+1), F j ≤ K * (2 * H b i) := by
    refine (Finset.sum_le_sum (fun j hj => hh j (Nat.le_of_lt_succ
      (Finset.mem_range.mp hj)))).trans ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (H_sum_le hb _) hK
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hin
  have h₂ : ∑ j ∈ Finset.range k, F (i+1+j) ≤ K * (∑' j, G j) := by
    calc
      _ ≤ ∑ j ∈ Finset.range k, K * G (j+i) := by
        refine Finset.sum_le_sum fun j hj => ?_
        rw [show i+1+j = j+i+1 by omega]
        exact ht _ (Nat.le_add_left i j) (by have h := Finset.mem_range.mp hj; omega)
      _ ≤ K * (∑' j, G j) := by
        rw [← Finset.mul_sum]
        refine mul_le_mul_of_nonneg_left ?_ hK
        refine (((summable_nat_add_iff i).mpr hG).sum_le_tsum _
          (fun j _ => hG₀ _)).trans ?_
        exact (le_add_of_nonneg_left (Finset.sum_nonneg (s := Finset.range i)
          (fun j _ => hG₀ j))).trans_eq (hG.sum_add_tsum_nat_add i)
  rw [show n+1 = i+1+k by omega,Finset.sum_range_add]
  refine (add_le_add h₁ h₂).trans ?_
  have hw₀ : 0 ≤ ∑' j, G j := tsum_nonneg hG₀
  have hw := le_mul_of_one_le_right (mul_nonneg hK hw₀) (one_le_H b i)
  linarith only [hw]

variable {first R ρ γ Γ P : ℝ} {g : Rows} {q : Profile} {θ : ℕ → Path}
variable {u : ℕ → Velocity} {f : ℕ → Smooth} {p : Smooth} {φ : ℕ → ℕ}
variable {χ : Path} {v : Velocity}

theorem actual_samples (ha : 1 < α) (hu : α < 2) (hb : 40 ≤ b)
    (hf : 0 < first) (hρ : 0 < ρ) (hR : 0 < R) (hγ : 0 < γ) (hA : 0 < A)
    (hs : ∀ n, Solves α (f n).val (T b) (θ n) (u n))
    (he : Expansion (T b) (amplitudes α b first g) q θ)
    (hg : ∀ n, Growth b c C n (g n))
    (hw : ∀ n, EndStretch b γ Γ A n (g n)) (hq : Geometry b first ρ R g q)
    (hφ : StrictMono φ) (hc : Tendsto (f ∘ φ) atTop (𝓝 p))
    (hm : Maximal α (center p.val) χ v)
    (hl : lifetime α (center p.val) = ENNReal.ofReal (T b)) :
    UpperSamples b (T b) v := by
  intro δ hδ hδ'
  have hα := zero_lt_one.trans ha
  have hb₁ : 1 ≤ b := by linarith
  have hb₀ := zero_lt_one.trans_le hb₁
  have hanti := window_antitone (show max 1 (39+δ) ≤ b from max_le hb₁ (by linarith))
  let K := plateauConstant α ρ * (2:ℝ) ^ α
  have hp := plateauConstant_pos ha hu hρ
  have hK : 0 < K := mul_pos hp (Real.rpow_pos_of_pos (by norm_num) _)
  let G (j : ℕ) := H b (j+1) * Real.exp (-(α*γ*A)*L b j ^ δ)
  have hG : Summable G := (Subexponential.scale_H hb₀ hδ 1).summable hb₀ hδ
    (mul_pos (mul_pos hα hγ) hA)
  have hG₀ (j) : 0 ≤ G j := (mul_pos (H_pos _ _) (Real.exp_pos _)).le
  refine ⟨K * (2+∑' j, G j),mul_pos hK (add_pos_of_pos_of_nonneg (by norm_num)
    (tsum_nonneg hG₀)), A,hA,?_⟩
  filter_upwards [(tendsto_scaled_window hb₀ hA (39+δ)).eventually
    (Ioc_mem_nhdsGT (T_pos b))] with i hτ
  let τ := A * window b (39+δ) i
  let t := T b - τ
  have ht : t ∈ Ico 0 (T b) := ⟨sub_nonneg.mpr hτ.2,sub_lt_self _ hτ.1⟩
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
  change rotation (v t) 0 ≤ K * (2 + ∑' j, G j) * H b i
  rw [← hrot]
  refine le_of_tendsto (Z_limit ha hu.le hs hc hm hl ht) ?_
  filter_upwards [hφ.tendsto_atTop.eventually (eventually_ge_atTop i)] with n hn
  change Z α (θ (φ n) t) ≤ K * (2 + ∑' j, G j) * H b i
  rw [he.Z_sum ha hu (φ n) ht' (Lifetime.slice (hs (φ n)) ht')]
  have hbound (j : ℕ) (hj : j ≤ φ n) :=
    (contribution_bounds ha hu hf hρ hR he hg hq hj ht').2.2
  refine finite_head_tail (F := fun j => amplitudes α b first g (φ n) j * Z α (q (φ n) j t))
    hb₁ hK.le hG hG₀ hn ?_ ?_
  · intro j hj
    refine (hbound _ (hj.trans hn)).trans ?_
    rw [show K = plateauConstant α ρ * (2:ℝ)^α from rfl, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hp.le
    cases j with
    | zero =>
      rw [rate,H_zero,mul_one]
      exact Real.one_le_rpow (by norm_num) hα.le
    | succ j =>
      exact rate_upper (g := g) hα (hg (φ n))
        ((Nat.le_succ j).trans (hj.trans hn)) ht'
  · intro j hj hj'
    refine (hbound _ hj').trans ?_
    rw [show K = plateauConstant α ρ * (2:ℝ)^α from rfl, mul_assoc]
    exact mul_le_mul_of_nonneg_left (rate_off_power hα hb₀ hA hδ' (hg (φ n)) (hw (φ n))
      ((Nat.le_succ j).trans hj') (Ioc_subset_Icc_self hτ)
      (mul_le_mul_of_nonneg_left (hanti hj) hA.le)) hp.le

theorem actual_secondary (ha : 1 < α) (hu : α < 2) (hb : 40 ≤ b)
    (hf : 0 < first) (hρ : 0 < ρ) (hR : 0 < R)
    (hγ : 0 < γ) (hΓ : 0 < Γ) (hA : 0 < A)
    (hs : ∀ n, Solves α (f n).val (T b) (θ n) (u n))
    (he : Expansion (T b) (amplitudes α b first g) q θ)
    (hg : ∀ n, Growth b c C n (g n))
    (hw : ∀ n, EndStretch b γ Γ A n (g n)) (hq : Geometry b first ρ R g q)
    (hφ : StrictMono φ) (hc : Tendsto (f ∘ φ) atTop (𝓝 p))
    (hm : Maximal α (center p.val) χ v)
    (hl : lifetime α (center p.val) = ENNReal.ofReal (T b)) (hP : 0 < P) :
    liminf (secondary P (fun t => (T b / P) • v (T b / P * t))) (𝓝[<] P) = 117/5 := by
  have hb₀ : 0 < b := lt_of_lt_of_le (by norm_num) hb
  have hp := div_pos (T_pos b) hP
  have heq := div_mul_cancel₀ (T b) hP.ne'
  have hwin := actual_active ha hu hb₀ hf hρ hR hΓ hA hs he hg hw hq hφ hc hm hl
  have hsamp := actual_samples ha hu hb hf hρ hR hγ hA hs he hg hw hq hφ hc hm hl
  have ho := actual_order ha hu hb hf hρ hR hγ hΓ hA hs he hg hw hq hφ hc hm hl
  have hsol := Rescale.maximal hp hm
  have hl' := Rescale.lifetime_prescribed (T_pos b) hP hl
  have hsolve := fun (s : ℝ) (hs₀ : 0 < s) (hsP : s < P) =>
    hsol.solves s hs₀ (((ENNReal.ofReal_lt_ofReal_iff hP).mpr hsP).trans_eq hl'.symm)
  exact secondary_order hb₀ ((ho.rescale hp heq).physical ha hu.le hP hsolve)
    (hwin.rescale hp heq) (hsamp.rescale hp heq)

/-- Both rate conclusions and the positive-width lower windows on a
single scaled velocity. In particular `Active.weak_failure` applies. -/
theorem actual_rates (ha : 1 < α) (hu : α < 2) (hb : 40 ≤ b)
    (hf : 0 < first) (hρ : 0 < ρ) (hR : 0 < R)
    (hγ : 0 < γ) (hΓ : 0 < Γ) (hA : 0 < A)
    (hs : ∀ n, Solves α (f n).val (T b) (θ n) (u n))
    (he : Expansion (T b) (amplitudes α b first g) q θ)
    (hg : ∀ n, Growth b c C n (g n))
    (hw : ∀ n, EndStretch b γ Γ A n (g n)) (hq : Geometry b first ρ R g q)
    (hφ : StrictMono φ) (hc : Tendsto (f ∘ φ) atTop (𝓝 p))
    (hm : Maximal α (center p.val) χ v)
    (hl : lifetime α (center p.val) = ENNReal.ofReal (T b)) (hP : 0 < P) :
    liminf (secondary P (fun t => (T b / P) • v (T b / P * t))) (𝓝[<] P) = 117/5 ∧
    (∀ r : ℝ, 0 < r →
      (MeasureTheory.IntegrableOn (fun t => |rotation ((T b / P) • v (T b / P * t)) 0| ^ r)
        (Ico 0 P) ↔ r < 16/25)) ∧
    Active b P (fun t => (T b / P) • v (T b / P * t)) := by
  have hb₀ : 0 < b := lt_of_lt_of_le (by norm_num) hb
  have hwin := actual_active ha hu hb₀ hf hρ hR hΓ hA hs he hg hw hq hφ hc hm hl
  exact ⟨actual_secondary ha hu hb hf hρ hR hγ hΓ hA hs he hg hw hq hφ hc hm hl hP,
    fun _ hr => actual_integrability ha hu hb hf hρ hR hγ hΓ hA hs he hg hw hq hφ hc hm hl hP hr,
    hwin.rescale (div_pos (T_pos b) hP) (div_mul_cancel₀ _ hP.ne')⟩

end GsqgSingular.StripLimit.ScaleTrace

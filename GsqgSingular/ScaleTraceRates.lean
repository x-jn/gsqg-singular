/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.ScaleTrace
public import GsqgSingular.FlowBasic
public import Mathlib.Analysis.SpecialFunctions.Integrability.Basic

@[expose] public section

/-!
# Time integrability of minus curl at the origin

The upper bound follows from the upper logarithmic order. Divergence at
the borderline needs the width of each active interval. We keep that
information through the passage to the maximal solution and the change
of lifespan.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ENNReal
namespace GsqgSingular.StripLimit
open SmoothStability SmoothLimit Terminal Scales LayerScale

variable {α b S P a r : ℝ} {χ : Path} {v : Velocity} {z : Field}

namespace ScaleTrace

theorem continuous_curl (hs : ∀ s : ℝ, 0 < s → s < S → Solves α z s χ v) :
    ContinuousOn (fun t => rotation (v t) 0) (Ico 0 S) := by
  intro t ht
  obtain ⟨s,hts,hsS⟩ := exists_between ht.2
  have hc : ContinuousOn (fun t => fderiv ℝ (v t) 0) (Icc 0 s) :=
    (TorusFlow.of_solves (hs s (ht.1.trans_lt hts) hsS)).derivative.comp
      (continuousOn_id.prodMk continuousOn_const) (fun _ h => ⟨h,trivial⟩)
  have hr : ContinuousOn (fun t => rotation (v t) 0) (Icc 0 s) :=
    (hc.clm_apply (continuousOn_const (c := ((0,1) : Point)))).fst.sub
      (hc.clm_apply (continuousOn_const (c := ((1,0) : Point)))).snd
  apply (hr t ⟨ht.1,hts.le⟩).mono_of_mem_nhdsWithin
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hts)] with x hx h
  exact ⟨hx.1,le_of_lt h⟩

private theorem below_cutoff (ho : PhysicalOrders S v) (hr : 0 < r) (hr' : r < 16/25) :
    ∃ d : ℝ, -1 < d ∧ ∀ᶠ t in 𝓝[<] S, |rotation (v t) 0| ^ r ≤ (S-t)^d := by
  have hB : IsBoundedUnder (· ≤ ·) (𝓝[<] S) (curlRatio S v) := by
    by_contra h
    have he : {x | ∀ᶠ t in 𝓝[<] S, curlRatio S v t ≤ x} = ∅ :=
      Set.eq_empty_of_forall_notMem fun x hx => h ⟨x,hx⟩
    have hu := ho.2.2.1
    rw [limsup_eq, he, Real.sInf_empty] at hu
    norm_num at hu
  obtain ⟨q,hq,hq'⟩ := exists_between (show (25:ℝ)/16 < 1/r by
    rw [lt_div_iff₀ hr]
    linarith)
  refine ⟨-(q*r), neg_lt_neg ((lt_div_iff₀ hr).mp hq'), ?_⟩
  have hu := eventually_lt_of_limsup_lt (ho.2.2.1.trans_lt hq) hB
  filter_upwards [hu, ho.1.eventually_gt_atTop 0, Ioo_mem_nhdsLT (sub_lt_self S one_pos)]
    with t hq'' ht ht'
  have ht₀ := sub_pos.mpr ht'.2
  have ht₁ : S-t < 1 := by linarith only [ht'.1]
  have hz : 0 < rotation (v t) 0 := pos_of_mul_pos_right ht ht₀.le
  have hlog : 0 < Real.log (S-t)⁻¹ := Real.log_pos (one_lt_inv₀ ht₀ |>.mpr ht₁)
  rw [curlRatio] at hq''
  have hle : Real.log (rotation (v t) 0) ≤ q * Real.log (S-t)⁻¹ :=
    ((div_lt_iff₀ hlog).mp hq'').le
  rw [abs_of_pos hz, ← Real.log_le_log_iff (Real.rpow_pos_of_pos hz _)
    (Real.rpow_pos_of_pos ht₀ _), Real.log_rpow hz, Real.log_rpow ht₀]
  rw [Real.log_inv] at hle
  exact (mul_le_mul_of_nonneg_left hle hr.le).trans_eq (by ring)

/-- Positive-width, high-amplitude intervals, for every sufficiently
late generation. The constants allow a change of time and amplitude. -/
def Active (b S : ℝ) (v : Velocity) : Prop :=
  ∃ c > 0, ∃ d > 0, ∀ᶠ i in atTop, ∀ t ∈ Ioo (S - d*window b 39 i) S,
    c * H b (i+1) ≤ rotation (v t) 0

theorem Active.rescale (h : Active b S v) (hp : 0 < a) (he : a*P = S) :
    Active b P (fun t => a • v (a*t)) := by
  obtain ⟨c,hc,d,hd,h⟩ := h
  refine ⟨a*c,mul_pos hp hc,d/a,div_pos hd hp,?_⟩
  filter_upwards [h] with i hi
  intro t ht
  have h₁ := mul_lt_mul_of_pos_left ht.1 hp
  rw [mul_sub,he,← mul_assoc a, mul_div_cancel₀ _ hp.ne'] at h₁
  have h' := hi (a*t) ⟨h₁,(mul_lt_mul_of_pos_left ht.2 hp).trans_eq he⟩
  have hs : rotation (a • v (a*t)) 0 = a * rotation (v (a*t)) 0 := by
    rw [rotation,rotation,fderiv_const_smul_field,mul_sub]
    rfl
  change a*c*H b (i+1) ≤ rotation (a • v (a*t)) 0
  rw [hs,mul_assoc]
  exact mul_le_mul_of_nonneg_left h' hp.le

private theorem height (b : ℝ) (i : ℕ) : H b i ≤ (H b (i+1)) ^ ((16:ℝ)/25) := by
  rw [← Real.log_le_log_iff (H_pos _ _) (Real.rpow_pos_of_pos (H_pos _ _) _),
    Real.log_rpow (H_pos _ _), log_H_step]
  linarith only [sq_nonneg b]

theorem Active.large_interval (h : Active b S v) (hb : 0 < b) (hS : 0 < S)
    (hr : 16/25 ≤ r) (B : ℝ) :
    ∃ l ∈ Ico 0 S, ∃ y : ℝ, 1 ≤ y ∧ (∀ t ∈ Ioo l S, y < rotation (v t) 0) ∧
      B < (S-l) * y ^ r := by
  obtain ⟨c,hc,d,hd,h⟩ := h
  let K := (c/2) ^ ((16:ℝ)/25)
  have hK : 0 < K := Real.rpow_pos_of_pos (half_pos hc) _
  have ht := ((tendsto_window_mul_H hb (by norm_num : (0:ℝ) < 39)).const_mul_atTop
    (mul_pos hd hK)).eventually_gt_atTop B
  have hsmall : ∀ᶠ i in atTop, d * window b 39 i < S := by
    have hl := (tendsto_window hb 39).const_mul d
    rw [mul_zero] at hl
    exact hl.eventually (gt_mem_nhds hS)
  have hlarge : ∀ᶠ i in atTop, 1 ≤ (c/2) * H b (i+1) :=
    (((tendsto_H hb).const_mul_atTop (half_pos hc)).comp
      (tendsto_add_atTop_nat 1)).eventually_ge_atTop 1
  obtain ⟨i,hi,hi',hi'',hi'''⟩ := (h.and (hsmall.and (hlarge.and ht))).exists
  have hw := mul_pos hd (window_pos b 39 i)
  refine ⟨S - d * window b 39 i,⟨sub_nonneg.mpr hi'.le,sub_lt_self _ hw⟩,
    (c/2) * H b (i+1),hi'',fun t ht' =>
      (mul_lt_mul_of_pos_right (half_lt_self hc) (H_pos _ _)).trans_le (hi t ht'),?_⟩
  rw [sub_sub_cancel]
  have hh : K * H b i ≤ (c/2 * H b (i+1)) ^ r := by
    refine (mul_le_mul_of_nonneg_left (height b i) hK.le).trans ?_
    rw [show K = (c/2) ^ ((16:ℝ)/25) from rfl, ← Real.mul_rpow (half_pos hc).le (H_pos _ _).le]
    exact Real.rpow_le_rpow_of_exponent_le hi'' hr
  refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left hh hw.le)
  exact hi'''.trans_eq (by ring)

/-- The borderline time distribution fails even the weak power bound. -/
theorem Active.weak_failure (h : Active b S v) (hb : 0 < b) (hS : 0 < S)
    (hr : 16/25 ≤ r) (B : ℝ) :
    ∃ y : ℝ, 1 ≤ y ∧ B < volume.real {t ∈ Ico 0 S | y < |rotation (v t) 0|} * y ^ r := by
  obtain ⟨l,hl,y,hy,hw,hB⟩ := h.large_interval hb hS hr B
  let E := {t ∈ Ico 0 S | y < |rotation (v t) 0|}
  have hsub : Ioo l S ⊆ E := fun t ht =>
    ⟨⟨hl.1.trans ht.1.le,ht.2⟩,(hw t ht).trans_le (le_abs_self _)⟩
  have hfin : volume E ≠ ⊤ := (measure_mono (show E ⊆ Ico 0 S from
    fun _ hx => hx.1)).trans_lt measure_Ico_lt_top |>.ne
  have hm := measureReal_mono hsub hfin
  rw [Real.volume_real_Ioo_of_le hl.2.le] at hm
  exact ⟨y,hy,hB.trans_le (mul_le_mul_of_nonneg_right hm
    (Real.rpow_nonneg (zero_le_one.trans hy) _))⟩

theorem Active.not_integrable (h : Active b S v) (hb : 0 < b) (hS : 0 < S)
    (hr : 16/25 ≤ r) :
    ¬ IntegrableOn (fun t => |rotation (v t) 0| ^ r) (Ico 0 S) := by
  intro hint
  let f := fun t => |rotation (v t) 0| ^ r
  obtain ⟨l,hl,y,hy,hw,hB⟩ := h.large_interval hb hS hr (∫ t in Ico 0 S, f t)
  have hsub : Ioo l S ⊆ Ico 0 S := fun _ h' => ⟨hl.1.trans h'.1.le,h'.2⟩
  have hwin : ∀ t ∈ Ioo l S, y ^ r ≤ f t := fun t ht =>
    Real.rpow_le_rpow (zero_le_one.trans hy) ((hw t ht).le.trans (le_abs_self _))
      ((by norm_num : (0:ℝ) ≤ 16/25).trans hr)
  have hcst : IntegrableOn (fun _ => y ^ r) (Ioo l S) :=
    integrableOn_const measure_Ioo_lt_top.ne
  have hi : (∫ _t in Ioo l S, y ^ r) ≤ ∫ t in Ico 0 S, f t :=
    (setIntegral_mono_on hcst (hint.mono_set hsub) measurableSet_Ioo hwin).trans
      (setIntegral_mono_set hint
        (Eventually.of_forall fun _ => Real.rpow_nonneg (abs_nonneg _) _)
        (Eventually.of_forall fun _ h' => hsub h'))
  rw [setIntegral_const, Real.volume_real_Ioo_of_le hl.2.le, smul_eq_mul] at hi
  exact (not_lt_of_ge hi) hB

end ScaleTrace

theorem PhysicalOrders.integrable (ho : PhysicalOrders S v) (hS : 0 < S)
    (hs : ∀ s : ℝ, 0 < s → s < S → Solves α z s χ v) (hr : 0 < r) (hr' : r < 16/25) :
    IntegrableOn (fun t => |rotation (v t) 0| ^ r) (Ico 0 S) := by
  obtain ⟨d,hd,he⟩ := ScaleTrace.below_cutoff ho hr hr'
  obtain ⟨s,hsS,hbound⟩ := (nhdsLT_basis S).eventually_iff.mp he
  obtain ⟨u,hu,huS⟩ := exists_between (max_lt hS hsS)
  have hu₀ := (le_max_left _ _).trans_lt hu
  have hus := (le_max_right _ _).trans_lt hu
  let f := fun t => |rotation (v t) 0| ^ r
  have hc₀ : ContinuousOn (fun t => |rotation (v t) 0|) (Ico 0 S) := by
    simpa only [Real.norm_eq_abs] using (ScaleTrace.continuous_curl hs).norm
  have hc : ContinuousOn f (Ico 0 S) :=
    hc₀.rpow_const fun _ _ => Or.inr hr.le
  have hsub : Icc 0 u ⊆ Ico 0 S := fun _ h => ⟨h.1,h.2.trans_lt huS⟩
  have h₁ : IntegrableOn f (Icc 0 u) := (hc.mono hsub).integrableOn_compact isCompact_Icc
  have h₂ : IntegrableOn (fun t => (S-t)^d) (Ioo 0 S) := by
    rw [← intervalIntegrable_iff_integrableOn_Ioo_of_le hS.le]
    simpa only [sub_zero,sub_self] using
      (intervalIntegral.intervalIntegrable_rpow' (a := S) (b := 0) hd).comp_sub_left S
  have h₃ : Ioo u S ⊆ Ioo 0 S := fun _ h => ⟨hu₀.trans h.1,h.2⟩
  have h₄ : IntegrableOn f (Ioo u S) := by
    refine Integrable.mono' (h₂.mono_set h₃)
      ((hc.mono (h₃.trans Ioo_subset_Ico_self)).aestronglyMeasurable measurableSet_Ioo) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ f t from Real.rpow_nonneg (abs_nonneg _) _)]
    exact hbound ⟨hus.trans ht.1,ht.2⟩
  refine (h₁.union h₄).mono_set ?_
  intro t ht
  rcases le_or_gt t u with h|h
  · exact Or.inl ⟨ht.1,h⟩
  · exact Or.inr ⟨h,ht.2⟩

namespace ScaleTrace

variable {first c C R ρ γ Γ A : ℝ} {g : Rows} {q : Profile} {θ : ℕ → Path}
variable {u : ℕ → Velocity} {f : ℕ → Smooth} {p : Smooth} {φ : ℕ → ℕ}

/-- The width bound passes from a single activated layer in every
sufficiently long row to the curl of one maximal solution. -/
theorem actual_active (ha : 1 < α) (hu : α < 2) (hb : 0 < b)
    (hf : 0 < first) (hρ : 0 < ρ) (hR : 0 < R) (hΓ : 0 < Γ) (hA : 0 < A)
    (hs : ∀ n, Solves α (f n).val (T b) (θ n) (u n))
    (he : Expansion (T b) (amplitudes α b first g) q θ)
    (hg : ∀ n, Growth b c C n (g n))
    (hw : ∀ n, EndStretch b γ Γ A n (g n)) (hq : Geometry b first ρ R g q)
    (hφ : StrictMono φ) (hc : Tendsto (f ∘ φ) atTop (𝓝 p))
    (hm : Maximal α (center p.val) χ v)
    (hl : lifetime α (center p.val) = ENNReal.ofReal (T b)) :
    Active b (T b) v := by
  obtain ⟨N,hN⟩ := large_enough hb hA
  have hk := areaConstant_pos ha hu hρ hR
  refine ⟨areaConstant α ρ R * Real.exp (-Γ) ^ α,
    mul_pos hk (Real.rpow_pos_of_pos (Real.exp_pos _) _), 1, one_pos, ?_⟩
  filter_upwards [eventually_ge_atTop N, (tendsto_window hb 39).eventually (gt_mem_nhds (T_pos b))]
    with i hi hwT
  intro t ht
  rw [one_mul] at ht
  have ht' : t ∈ Ico 0 (T b) := ⟨(sub_nonneg.mpr (le_of_lt hwT)).trans ht.1.le,ht.2⟩
  have ht'' := Ico_subset_Icc_self ht'
  obtain ⟨s,hts,hsT⟩ := exists_between ht.2
  have hsol := hm.solves s (ht'.1.trans_lt hts)
    (((ENNReal.ofReal_lt_ofReal_iff (T_pos b)).mpr hsT).trans_eq hl.symm)
  have htt : t ∈ Icc 0 s := ⟨ht'.1,hts.le⟩
  have hvc : Continuous (v t) :=
    (TorusFlow.of_solves hsol).continuous.comp_continuous (f := fun x => (t,x))
      (continuous_const.prodMk continuous_id) (fun _ => ⟨htt,trivial⟩)
  have hrot : Z α (χ t) = rotation (v t) 0 :=
    Z_eq_rotation ha hu.le (Lifetime.slice hsol htt) hvc (hsol.law _ htt)
  rw [← hrot]
  refine ge_of_tendsto (Z_limit ha hu.le hs hc hm hl ht') ?_
  filter_upwards [hφ.tendsto_atTop.eventually (eventually_ge_atTop (i+1))] with n hn
  change areaConstant α ρ R * Real.exp (-Γ) ^ α * H b (i+1) ≤ Z α (θ (φ n) t)
  rw [he.Z_sum ha hu (φ n) ht'' (Lifetime.slice (hs (φ n)) ht'')]
  have ha' (j : ℕ) (hj : j ≤ φ n) :=
    contribution_bounds ha hu hf hρ hR he hg hq hj ht''
  have hτ : T b - t ∈ Icc 0 (T b) := ⟨sub_nonneg.mpr ht.2.le,sub_le_self _ ht'.1⟩
  have hrate := rate_on (zero_lt_one.trans ha) hΓ (hg (φ n)) (hw (φ n))
    ((Nat.le_succ _).trans hn) hτ (hN i hi) (by linarith only [ht.1])
  rw [sub_sub_cancel] at hrate
  rw [mul_assoc]
  refine ((mul_le_mul_of_nonneg_left hrate hk.le).trans (ha' _ hn).2.1).trans ?_
  exact Finset.single_le_sum (f := fun j =>
    amplitudes α b first g (φ n) j * Z α (q (φ n) j t)) (fun j hj =>
    (ha' j (Nat.le_of_lt_succ (Finset.mem_range.mp hj))).1)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))

/-- The exact time-integrability threshold for the physical curl at
any prescribed positive lifespan. All inputs refer to the same finite
rows and selected limit as in `actual_order`. -/
theorem actual_integrability (ha : 1 < α) (hu : α < 2) (hb : 40 ≤ b)
    (hf : 0 < first) (hρ : 0 < ρ) (hR : 0 < R)
    (hγ : 0 < γ) (hΓ : 0 < Γ) (hA : 0 < A)
    (hs : ∀ n, Solves α (f n).val (T b) (θ n) (u n))
    (he : Expansion (T b) (amplitudes α b first g) q θ)
    (hg : ∀ n, Growth b c C n (g n))
    (hw : ∀ n, EndStretch b γ Γ A n (g n)) (hq : Geometry b first ρ R g q)
    (hφ : StrictMono φ) (hc : Tendsto (f ∘ φ) atTop (𝓝 p))
    (hm : Maximal α (center p.val) χ v)
    (hl : lifetime α (center p.val) = ENNReal.ofReal (T b))
    (hP : 0 < P) (hr : 0 < r) :
    IntegrableOn (fun t => |rotation ((T b / P) • v (T b / P * t)) 0| ^ r)
      (Ico 0 P) ↔ r < 16/25 := by
  have hb₀ : 0 < b := lt_of_lt_of_le (by norm_num) hb
  have hp := div_pos (T_pos b) hP
  have heq := div_mul_cancel₀ (T b) hP.ne'
  refine ⟨fun hint => lt_of_not_ge fun hr' => ?_, fun hr' => ?_⟩
  · have hwin := actual_active ha hu hb₀ hf hρ hR hΓ hA hs he hg hw hq hφ hc hm hl
    exact (hwin.rescale hp heq).not_integrable hb₀ hP hr' hint
  · have ho := actual_order ha hu hb hf hρ hR hγ hΓ hA hs he hg hw hq hφ hc hm hl
    have hsol := Rescale.maximal hp hm
    have hl' := Rescale.lifetime_prescribed (T_pos b) hP hl
    have hsolve := fun (s : ℝ) (hs₀ : 0 < s) (hsP : s < P) =>
      hsol.solves s hs₀ (((ENNReal.ofReal_lt_ofReal_iff hP).mpr hsP).trans_eq hl'.symm)
    exact ((ho.rescale hp heq).physical ha hu.le hP hsolve).integrable hP hsolve hr hr'

end ScaleTrace
end GsqgSingular.StripLimit

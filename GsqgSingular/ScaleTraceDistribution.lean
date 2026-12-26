/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.ScaleTraceQuadratic

@[expose] public section

/-!
# The lower envelope of the time distribution

The lower pointwise envelope forces a lower distribution bound at
every large level. To get an upper bound along selected levels, we
control all earlier times by the value at the selected time.
-/

noncomputable section
open Set Filter Real MeasureTheory
open scoped Topology ENNReal
namespace GsqgSingular.StripLimit.ScaleTrace
open SmoothStability SmoothLimit Terminal Scales LayerScale

variable {S y τ σ d ε : ℝ} {v : Velocity}

def lowTail (S : ℝ) (v : Velocity) (y : ℝ) : ℝ :=
  volume.real {t ∈ Ico 0 S | y < rotation (v t) 0} * y / gauge y⁻¹

def TailEnvelope (S : ℝ) (v : Velocity) : Prop :=
  ∃ c > 0, ∃ C > 0, (∀ᶠ y in atTop, c ≤ lowTail S v y) ∧
    ∃ᶠ y in atTop, lowTail S v y ≤ C

theorem TailEnvelope.positive (h : TailEnvelope S v) :
    0 < liminf (lowTail S v) atTop := by
  obtain ⟨c,hc,C,_,hl,hu⟩ := h
  rw [liminf_eq]
  refine hc.trans_le (le_csSup ⟨C,?_⟩ hl)
  intro x hx
  change ∀ᶠ y in atTop, x ≤ lowTail S v y at hx
  obtain ⟨y,hy,hx'⟩ := (hu.and_eventually hx).exists
  exact hx'.trans hy

theorem gauge_antitone (hτ : 0 < τ) (hle : τ ≤ σ) (hσ : σ ≤ 1) :
    gauge σ ≤ gauge τ := by
  have hp := hτ.trans_le hle
  have h := Real.log_le_log (inv_pos.mpr hp) (inv_anti₀ hτ hle)
  exact mul_le_mul h (exp_le_exp.mpr (mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt h) (by norm_num : (0:ℝ) ≤ 117/5))) (exp_pos _).le
    ((Real.log_nonneg ((one_le_inv₀ hp).mpr hσ)).trans h)

private def cut (d y : ℝ) := d * gauge y⁻¹ / y

private theorem cut_bounds (hd : 0 < d) (hd' : d ≤ 1) (hε : 0 < ε) :
    ∀ᶠ y in atTop, 1 < y ∧ cut d y ∈ Ioo 0 ε ∧
      exp (-468)/2 * gauge y⁻¹ ≤ gauge (cut d y) := by
  filter_upwards [eventually_gt_atTop (1:ℝ),Real.tendsto_log_atTop.eventually_ge_atTop 3600,
    Real.tendsto_log_atTop.eventually_gt_atTop (-2 * log ε)] with y hy hx hx'
  have hy₀ := zero_lt_one.trans hy
  have hx₀ := Real.log_pos hy
  have hu : 60 ≤ √(log y) := (Real.le_sqrt' (by norm_num : (0:ℝ) < 60)).mpr
    (by norm_num; exact hx)
  have hu₀ := Real.sqrt_pos.mpr hx₀
  have hu' := Real.sq_sqrt hx₀.le
  have hlog : log (log y) ≤ 2 * (√(log y) - 1) := by
    have h := Real.log_pow (√(log y)) 2
    rw [hu'] at h
    push_cast at h
    linarith only [h,Real.log_le_sub_one_of_pos hu₀]
  have hg := gauge_pos (inv_pos.mpr hy₀) ((inv_lt_one₀ hy₀).mpr hy)
  have hp : 0 < cut d y := div_pos (mul_pos hd hg) hy₀
  have he : log (cut d y)⁻¹ = log y - log d - log (log y) - (117/5)*√(log y) := by
    rw [log_inv,cut,Real.log_div (mul_pos hd hg).ne' hy₀.ne',Real.log_mul hd.ne' hg.ne',
      gauge,inv_inv,Real.log_mul hx₀.ne' (exp_pos _).ne',log_exp]
    ring
  have h₁ : log y / 2 ≤ log (cut d y)⁻¹ := by
    linarith only [he,hlog,Real.log_nonpos hd.le hd',hu,hu',mul_le_mul_of_nonneg_right hu hu₀.le]
  have h₂ : √(log y) - 20 ≤ √(log (cut d y)⁻¹) := by
    apply (Real.le_sqrt' (by linarith only [hu] : 0 < √(log y)-20)).mpr
    linarith only [he,hlog,Real.log_nonpos hd.le hd',hu',hu]
  refine ⟨hy,⟨hp,?_⟩,?_⟩
  · rw [← Real.log_lt_log_iff hp hε]
    rw [log_inv] at h₁
    linarith only [h₁,hx']
  · have h₃ : exp (-468) * exp ((117/5)*√(log y)) ≤
        exp ((117/5)*√(log (cut d y)⁻¹)) := by
      rw [← exp_add,exp_le_exp]
      linarith only [h₂]
    refine le_trans ?_ (mul_le_mul h₁ h₃ (mul_pos (exp_pos _) (exp_pos _)).le
      ((half_pos hx₀).le.trans h₁))
    rw [gauge,inv_inv]
    exact le_of_eq (by ring)

theorem ExactEnvelope.tail_lower (h : ExactEnvelope S v) (hS : 0 < S) :
    ∃ c > 0, ∀ᶠ y in atTop, c ≤ lowTail S v y := by
  obtain ⟨c,hc,_,_,hl,_⟩ := h
  obtain ⟨s,hs,hs'⟩ := (nhdsLT_basis S).eventually_iff.mp hl
  let d := min 1 (c * (exp (-468)/2))
  have hd : 0 < d := lt_min one_pos (mul_pos hc (half_pos (exp_pos _)))
  let ε := min S (min 1 (S-s))
  have hε : 0 < ε := lt_min hS (lt_min one_pos (sub_pos.mpr hs))
  refine ⟨d,hd,?_⟩
  filter_upwards [cut_bounds hd (min_le_left _ _) hε] with y hy
  have hy₀ := zero_lt_one.trans hy.1
  have hg := gauge_pos (inv_pos.mpr hy₀) ((inv_lt_one₀ hy₀).mpr hy.1)
  have hδ := hy.2.1
  have hl₀ := hδ.2.trans_le (min_le_left _ _)
  have hl₁ := hδ.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hl₂ := hδ.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  let E := {t ∈ Ico 0 S | y < rotation (v t) 0}
  have hsub : Ioo (S-cut d y) S ⊆ E := by
    intro t ht
    have hτ := sub_pos.mpr ht.2
    have hτ' : S-t < cut d y := by linarith only [ht.1]
    have hv := hs' (show t ∈ Ioo s S from ⟨by linarith only [hl₂,ht.1],ht.2⟩)
    rw [normalizedCurl,le_div_iff₀ (gauge_pos hτ (hτ'.trans hl₁))] at hv
    refine ⟨⟨by linarith only [ht.1,hl₀],ht.2⟩,(mul_lt_mul_iff_right₀ hτ).mp ?_⟩
    refine (mul_lt_mul_of_pos_right hτ' hy₀).trans_le ?_
    rw [cut,div_mul_cancel₀ _ hy₀.ne']
    have hle : d ≤ c * (exp (-468)/2) := min_le_right _ _
    refine (mul_le_mul_of_nonneg_right hle hg.le).trans ?_
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left
      (hy.2.2.trans (gauge_antitone hτ hτ'.le hl₁.le)) hc.le).trans hv
  have hfin : volume E ≠ ⊤ := (measure_mono (show E ⊆ Ico 0 S from
    fun _ hx => hx.1)).trans_lt measure_Ico_lt_top |>.ne
  have hm := measureReal_mono hsub hfin
  rw [Real.volume_real_Ioo_of_le (sub_le_self _ hδ.1.le),sub_sub_cancel,cut] at hm
  exact (le_div_iff₀ hg).mpr ((div_le_iff₀ hy₀).mp hm)

theorem ExactEnvelope.tail_upper (h : ExactEnvelope S v) (hS : 0 < S)
    (ho : PhysicalOrders S v) {K : ℝ} (hK : 0 < K)
    (hq : ∀ s ∈ Ico 0 S, ∀ t ∈ Ico 0 S, s ≤ t → rotation (v s) 0 ≤ K * rotation (v t) 0) :
    ∃ C > 0, ∃ᶠ y in atTop, lowTail S v y ≤ C := by
  obtain ⟨_,_,C,hC,_,hu⟩ := h
  refine ⟨K*C,mul_pos hK hC,frequently_atTop.mpr ?_⟩
  intro B
  have ht := (ho.1.const_mul_atTop hK).eventually_gt_atTop (max 1 B)
  have he : ∀ᶠ x in 𝓝[<] S, x ∈ Ioo 0 S := Ioo_mem_nhdsLT hS
  have he' : ∀ᶠ x in 𝓝[<] S, x ∈ Ioo (S-1) S := Ioo_mem_nhdsLT (sub_lt_self S one_pos)
  obtain ⟨t,h₀,h₁,ht₀,ht₁⟩ := (hu.and_eventually (ht.and (he.and he'))).exists
  let y := K * rotation (v t) 0
  have hτ := sub_pos.mpr ht₀.2
  have hτ' : S-t < 1 := by linarith only [ht₁.1]
  have h₂ : max 1 B < (S-t)*y := by
    unfold y
    rw [mul_left_comm]
    exact h₁
  have hy₀ := pos_of_mul_pos_right ((zero_lt_one.trans_le (le_max_left _ _)).trans h₂) hτ.le
  have h₃ := h₂.trans_le (mul_le_of_le_one_left hy₀.le hτ'.le)
  have hy := (le_max_left _ _).trans_lt h₃
  have hy' : y⁻¹ ≤ S-t :=
    (inv_le_iff_one_le_mul₀ hy₀).mpr ((le_max_left _ _).trans h₂.le)
  have hg := gauge_pos (inv_pos.mpr hy₀) ((inv_lt_one₀ hy₀).mpr hy)
  refine ⟨y,(le_max_right _ _).trans h₃.le,?_⟩
  have hsub : {s ∈ Ico 0 S | y < rotation (v s) 0} ⊆ Ico t S := by
    intro s hs
    refine ⟨?_,hs.1.2⟩
    by_contra! hlt
    exact (not_lt_of_ge (hq s hs.1 t (Ioo_subset_Ico_self ht₀) hlt.le)) hs.2
  have hfin : volume (Ico t S) ≠ ⊤ := measure_Ico_lt_top.ne
  have hm := measureReal_mono hsub hfin
  rw [Real.volume_real_Ico_of_le ht₀.2.le] at hm
  rw [lowTail,div_le_iff₀ hg]
  refine (mul_le_mul_of_nonneg_right hm hy₀.le).trans ?_
  unfold y
  rw [mul_left_comm, mul_assoc K C]
  rw [normalizedCurl,div_le_iff₀ (gauge_pos hτ hτ')] at h₀
  exact mul_le_mul_of_nonneg_left
    (h₀.trans (mul_le_mul_of_nonneg_left (gauge_antitone (inv_pos.mpr hy₀) hy' hτ'.le) hC.le))
    hK.le

variable {α b c C first R ρ γ Γ P A : ℝ} {g : Rows} {q : Profile} {θ : ℕ → Path}
variable {u : ℕ → Velocity} {f : ℕ → Smooth} {p : Smooth} {φ : ℕ → ℕ}
variable {χ : Path}

theorem actual_tail_envelope (ha : 1 < α) (hu : α < 2) (hb : 40 ≤ b)
    (hf : 0 < first) (hρ : 0 < ρ) (hR : 0 < R)
    (hγ : 0 < γ) (hΓ : 0 < Γ) (hA : 0 < A)
    (hs : ∀ n, Solves α (f n).val (T b) (θ n) (u n))
    (he : Expansion (T b) (amplitudes α b first g) q θ)
    (hg : ∀ n, Growth b c C n (g n))
    (hw : ∀ n, EndStretch b γ Γ A n (g n)) (hq : Geometry b first ρ R g q)
    (hφ : StrictMono φ) (hc : Tendsto (f ∘ φ) atTop (𝓝 p))
    (hm : Maximal α (center p.val) χ v)
    (hl : lifetime α (center p.val) = ENNReal.ofReal (T b)) (hP : 0 < P) :
    TailEnvelope P (fun t => (T b / P) • v (T b / P * t)) := by
  let K := plateauConstant α ρ * (2:ℝ)^α / areaConstant α ρ R
  have ha₀ := areaConstant_pos ha hu hρ hR
  have hK : 0 < K := div_pos (mul_pos (plateauConstant_pos ha hu hρ)
    (Real.rpow_pos_of_pos (by norm_num) _)) ha₀
  have hp := div_pos (T_pos b) hP
  have heq := div_mul_cancel₀ (T b) hP.ne'
  have ho := actual_order ha hu hb hf hρ hR hγ hΓ hA hs he hg hw hq hφ hc hm hl
  have hsol := Rescale.maximal hp hm
  have hl' := Rescale.lifetime_prescribed (T_pos b) hP hl
  have hsolve := fun (s : ℝ) (hs₀ : 0 < s) (hsP : s < P) =>
    hsol.solves s hs₀ (((ENNReal.ofReal_lt_ofReal_iff hP).mpr hsP).trans_eq hl'.symm)
  have hen := actual_envelope ha hu hb hf hρ hR hγ hΓ hA hs he hg hw hq hφ hc hm hl hP
  obtain ⟨k,hk,hk'⟩ := hen.tail_lower hP
  have hu' := hen.tail_upper hP ((ho.rescale hp heq).physical ha hu.le hP hsolve) hK
  refine ⟨k,hk,?_⟩
  have hcmp := actual_comparison ha hu hf hρ hR hs he hg hq hc hm hl hP
  specialize hu' (by
    intro s hs' t ht' hst
    unfold K
    conv_rhs => rw [div_mul_eq_mul_div]
    rw [le_div_iff₀ ha₀,mul_comm _ (areaConstant α ρ R)]
    exact (hcmp s hs' t ht' hst).2)
  obtain ⟨B,hB,hB'⟩ := hu'
  exact ⟨B,hB,hk',hB'⟩

/-- Pointwise and distribution envelopes, secondary order and the
strict time integrability cutoff on one prescribed maximal trajectory. -/
theorem actual_distribution (ha : 1 < α) (hu : α < 2) (hb : 40 ≤ b)
    (hf : 0 < first) (hρ : 0 < ρ) (hR : 0 < R)
    (hγ : 0 < γ) (hΓ : 0 < Γ) (hA : 0 < A)
    (hs : ∀ n, Solves α (f n).val (T b) (θ n) (u n))
    (he : Expansion (T b) (amplitudes α b first g) q θ)
    (hg : ∀ n, Growth b c C n (g n))
    (hw : ∀ n, EndStretch b γ Γ A n (g n)) (hq : Geometry b first ρ R g q)
    (hφ : StrictMono φ) (hc : Tendsto (f ∘ φ) atTop (𝓝 p))
    (hm : Maximal α (center p.val) χ v)
    (hl : lifetime α (center p.val) = ENNReal.ofReal (T b)) (hP : 0 < P) :
    let w : Velocity := fun t => (T b / P) • v (T b / P * t)
    (∀ r : ℝ, 0 < r → (IntegrableOn (fun t => |rotation (w t) 0| ^ r) (Ico 0 P) ↔
      r < 16/25)) ∧
    (∀ r : ℝ, 16/25 ≤ r → ∀ B : ℝ, ∃ y : ℝ, 1 ≤ y ∧
      B < volume.real {t ∈ Ico 0 P | y < |rotation (w t) 0|} * y ^ r) ∧
    liminf (secondary P w) (𝓝[<] P) = 117/5 ∧
    0 < liminf (normalizedCurl P w) (𝓝[<] P) ∧ 0 < limsup (topCurl P w) (𝓝[<] P) ∧
    0 < liminf (lowTail P w) atTop ∧ 0 < limsup (tail P w) atTop := by
  have h₁ := actual_rates ha hu hb hf hρ hR hγ hΓ hA hs he hg hw hq hφ hc hm hl hP
  have h₂ := actual_extrema ha hu hb hf hρ hR hγ hΓ hA hs he hg hw hq hφ hc hm hl hP
  have h₃ := actual_tail_envelope ha hu hb hf hρ hR hγ hΓ hA hs he hg hw hq hφ hc hm hl hP
  exact ⟨h₁.2.1,fun _ hr => h₁.2.2.weak_failure (by linarith) hP hr,h₁.1,
    h₂.1,h₂.2.1,h₃.positive,h₂.2.2⟩

end GsqgSingular.StripLimit.ScaleTrace

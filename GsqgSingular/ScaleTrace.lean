/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.StripLimitSymmetry
public import GsqgSingular.Prescribe

@[expose] public section

/-!
# Prescribing the lifespan with the entire closed trace

The Fourier law, the maximal pair and both endpoint fields scale with
the same amplitude. For the orders in remaining time, the substitution
τ ↦ aτ preserves the right neighbourhood filter. Its effect on the
logarithmic quotient is a vanishing error.
-/

noncomputable section
open Set Filter
open scoped Topology NNReal ENNReal

namespace GsqgSingular.StripLimit
open SmoothStability SmoothLimit Terminal Scales

variable {α S P a : ℝ} {χ : Path} {v : Velocity} {z : Field}

namespace ScaleTrace

theorem Z_smul (α a : ℝ) (f : Field) : Z α (a • f) = a * Z α f := by
  have he (k : Mode) :
      spectral α (a • f) k * Synthesis.basis k 0 =
        (a : ℂ) * (spectral α f k * Synthesis.basis k 0) := by
    rw [spectral, spectral, Rescale.fourier_smul]
    ring
  simp only [Z, fractional, Synthesis.realSeries, Synthesis.series, he,
    tsum_mul_left, Complex.re_ofReal_mul]

theorem map_remaining (hp : 0 < a) :
    map (a * ·) (𝓝[>] (0 : ℝ)) = 𝓝[>] 0 := by
  have hs : Function.Surjective (a * ·) := fun y => ⟨y/a, mul_div_cancel₀ _ hp.ne'⟩
  have h := map_comap_of_surjective hs (𝓝[>] (0 : ℝ))
  rwa [comap_mulLeft_nhdsGT_zero hp] at h

private theorem log_shift {g h : ℝ → ℝ} {l : Filter ℝ} [NeBot l]
    (hi : liminf h l = 1) (hs : limsup h l = 25/16)
    (hd : IsBoundedUnder (· ≥ ·) l h → IsBoundedUnder (· ≤ ·) l h →
      Tendsto (g - h) l (𝓝 0)) :
    liminf g l = 1 ∧ limsup g l = 25/16 := by
  -- These real liminf and limsup values are both nonzero, excluding empty
  -- sets of eventual lower and upper bounds.
  have hb : IsBoundedUnder (· ≥ ·) l h := by
    by_contra he
    have he' : {a | ∀ᶠ n in l, a ≤ h n} = ∅ :=
      Set.eq_empty_of_forall_notMem fun a ha => he ⟨a,ha⟩
    rw [liminf_eq,he',Real.sSup_empty] at hi
    exact zero_ne_one hi
  have hB : IsBoundedUnder (· ≤ ·) l h := by
    by_contra he
    have he' : {a | ∀ᶠ n in l, h n ≤ a} = ∅ :=
      Set.eq_empty_of_forall_notMem fun a ha => he ⟨a,ha⟩
    rw [limsup_eq,he',Real.sInf_empty] at hs
    norm_num at hs
  have ht := hd hb hB
  have h₁ := le_liminf_add ht.isBoundedUnder_ge ht.isBoundedUnder_le hb hB.isCoboundedUnder_ge
  have h₂ := liminf_add_le ht.isBoundedUnder_ge ht.isBoundedUnder_le hb hB.isCoboundedUnder_ge
  have h₃ := le_limsup_add hB hb.isCoboundedUnder_le ht.isBoundedUnder_le ht.isBoundedUnder_ge
  have h₄ := limsup_add_le ht.isBoundedUnder_ge ht.isBoundedUnder_le hb.isCoboundedUnder_le hB
  rw [add_comm h (g - h)] at h₃
  simp only [ht.liminf_eq,ht.limsup_eq,hi,hs,zero_add,add_zero,sub_add_cancel] at h₁ h₂ h₃ h₄
  exact ⟨le_antisymm h₂ h₁,le_antisymm h₄ h₃⟩

private theorem log_algebra {X Y A : ℝ} (hX : X ≠ 0) (hY : Y ≠ 0)
    (he : Y = X - A) (U : ℝ) :
    (1 - U/Y)/X * A = (A + U)/X - U/Y := by
  field_simp
  rw [he]
  ring

theorem rescale_ratio {q : ℝ → ℝ} (hp : 0 < a)
    (ht : Tendsto (fun τ => τ * q τ) (𝓝[>] (0 : ℝ)) atTop)
    (hi : liminf (orderRatio q) (𝓝[>] (0 : ℝ)) = 1)
    (hs : limsup (orderRatio q) (𝓝[>] (0 : ℝ)) = 25/16) :
    liminf (orderRatio (fun τ => a * q (a*τ))) (𝓝[>] (0 : ℝ)) = 1 ∧
    limsup (orderRatio (fun τ => a * q (a*τ))) (𝓝[>] (0 : ℝ)) = 25/16 := by
  let h := orderRatio q ∘ (a * ·)
  have hi' : liminf h (𝓝[>] (0 : ℝ)) = 1 := by
    rw [show h = orderRatio q ∘ (a * ·) from rfl, liminf_comp, map_remaining hp, hi]
  have hs' : limsup h (𝓝[>] (0 : ℝ)) = 25/16 := by
    rw [show h = orderRatio q ∘ (a * ·) from rfl, limsup_comp, map_remaining hp, hs]
  apply log_shift hi' hs'
  rintro ⟨b,hb⟩ ⟨B,hB⟩
  change ∀ᶠ τ in 𝓝[>] (0 : ℝ), b ≤ h τ at hb
  change ∀ᶠ τ in 𝓝[>] (0 : ℝ), h τ ≤ B at hB
  have hb' : ∀ᶠ τ in 𝓝[>] (0 : ℝ), 1-B ≤ 1-h τ :=
    hB.mono fun _ h' => sub_le_sub_left h' _
  have hB' : ∀ᶠ τ in 𝓝[>] (0 : ℝ), 1-h τ ≤ 1-b :=
    hb.mono fun _ h' => sub_le_sub_left h' _
  have hu : Tendsto (a * ·) (𝓝[>] (0 : ℝ)) (𝓝[>] 0) := (map_remaining hp).le
  have hlog : Tendsto (fun τ : ℝ => Real.log τ⁻¹) (𝓝[>] 0) atTop :=
    Real.tendsto_log_atTop.comp
      (tendsto_id (x := 𝓝[>] (0 : ℝ))).inv_tendsto_nhdsGT_zero
  have hd := (tendsto_bdd_div_atTop_nhds_zero hb' hB' hlog).mul_const (Real.log a)
  rw [zero_mul] at hd
  refine hd.congr' ?_
  filter_upwards [self_mem_nhdsWithin, (ht.comp hu).eventually_gt_atTop 0,
    hlog.eventually_gt_atTop 0, (hlog.comp hu).eventually_gt_atTop 0] with τ hτ hq hL hL'
  have hτ' : 0 < τ := hτ
  have hq' : 0 < q (a*τ) := pos_of_mul_pos_right hq (mul_pos hp hτ').le
  have hL₀ : Real.log τ⁻¹ ≠ 0 := hL.ne'
  have hL₁ : Real.log (a*τ)⁻¹ ≠ 0 := hL'.ne'
  have he : Real.log (a*τ)⁻¹ = Real.log τ⁻¹ - Real.log a := by
    rw [Real.log_inv, Real.log_inv, Real.log_mul hp.ne' hτ'.ne']
    ring
  simp only [Pi.sub_apply, h, Function.comp_apply, orderRatio, Real.log_mul hp.ne' hq'.ne']
  exact log_algebra hL₀ hL₁ he _

theorem tendsto_time (hp : 0 < a) (he : a*P = S) :
    Tendsto (a * ·) (𝓝[<] P) (𝓝[<] S) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
  · have ht := (tendsto_id.mono_left (nhdsWithin_le_nhds : 𝓝[<] P ≤ 𝓝 P)).const_mul a
    rwa [he] at ht
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact (mul_lt_mul_of_pos_left ht hp).trans_eq he

theorem uniform {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : ℝ → Point → E} {w : Point → E} (hp : 0 < a) (he : a*P = S)
    (h : TendstoUniformly u w (𝓝[<] S)) :
    TendstoUniformly (fun t => a • u (a*t)) (a • w) (𝓝[<] P) := by
  refine Metric.tendstoUniformly_iff.mpr fun ε hε => ?_
  filter_upwards [(tendsto_time hp he).eventually
    (Metric.tendstoUniformly_iff.mp h _ (div_pos hε hp))] with t ht
  intro x
  rw [Pi.smul_apply, Pi.smul_apply, dist_smul₀, Real.norm_eq_abs, abs_of_pos hp]
  exact (mul_lt_mul_of_pos_left (ht x) hp).trans_eq (mul_div_cancel₀ _ hp.ne')

theorem seminorm {u : Velocity} {w : Point → Point} {γ : ℝ}
    (hp : 0 < a) (he : a*P = S) (h : SmoothTrace.SeminormLimit S γ u w) :
    SmoothTrace.SeminormLimit P γ (fun t => a • u (a*t)) (a • w) := by
  intro ε hε
  filter_upwards [(tendsto_time hp he).eventually (h _ (div_pos hε hp))] with t ht
  intro x y
  simp only [Pi.smul_apply, ← smul_sub, dist_smul₀, Real.norm_eq_abs, abs_of_pos hp]
  simpa only [← mul_assoc, mul_div_cancel₀ _ hp.ne'] using
    mul_le_mul_of_nonneg_left (ht x y) hp.le

theorem holder {w : Point → Point} {β K : ℝ} (hp : 0 < a)
    (h : ∀ x y, dist (w x) (w y) ≤ K * dist x y ^ β) (x y : Point) :
    dist ((a • w) x) ((a • w) y) ≤ (a*K) * dist x y ^ β := by
  rw [Pi.smul_apply, Pi.smul_apply, dist_smul₀, Real.norm_eq_abs, abs_of_pos hp, mul_assoc]
  exact mul_le_mul_of_nonneg_left (h x y) hp.le

theorem derivative (a : ℝ) (f : Field) : gradient (a • f) = a • gradient f := by
  funext x
  rw [gradient, fderiv_const_smul_field]
  rfl

theorem jets (a : ℝ) (w : List Bool) (f : Field) :
    differential w (a • f) = a • differential w f := by
  induction w generalizing f with
  | nil => rfl
  | cons b w ih =>
    rw [differential, differential, fderiv_const_smul_field]
    exact ih (fun x => fderiv ℝ f x (Spatial.dir b))

theorem not_critical (hp : 0 < a) (h : ¬ CriticalAtZero α z) :
    ¬ CriticalAtZero α (a • z) := by
  rintro ⟨K,hK,r,hr,he⟩
  refine h ⟨K/a,div_pos hK hp,r,hr,fun x hx => ?_⟩
  have hd := he x hx
  rw [fderiv_const_smul_field, Pi.smul_apply, Pi.smul_apply,
    ← smul_sub a (fderiv ℝ z x) (fderiv ℝ z 0), norm_smul, Real.norm_eq_abs, abs_of_pos hp] at hd
  rw [div_mul_eq_mul_div, le_div_iff₀ hp, mul_comm _ a]
  exact hd

end ScaleTrace

theorem Orders.rescale (ho : Orders α S χ) (hp : 0 < a) (he : a*P = S) :
    Orders α P (fun t => a • χ (a*t)) := by
  have hq : observation α P (fun t => a • χ (a*t)) =
      (fun τ => a * observation α S χ (a*τ)) := by
    funext τ
    rw [observation, observation, ScaleTrace.Z_smul, mul_sub, he]
  rw [Orders, hq]
  refine ⟨?_, ScaleTrace.rescale_ratio hp ho.1 ho.2.1 ho.2.2⟩
  have ht : Tendsto (a * ·) (𝓝[>] (0 : ℝ)) (𝓝[>] 0) := (ScaleTrace.map_remaining hp).le
  exact (ho.1.comp ht).congr' <| Eventually.of_forall fun τ => by
    simp only [Function.comp_apply]
    ring

theorem FlatMaximum.rescale (hf : FlatMaximum S χ) (hp : 0 < a) (he : a*P = S) :
    FlatMaximum P (fun t => a • χ (a*t)) := by
  intro t ht
  have ht' : a*t ∈ Ico 0 S :=
    ⟨mul_nonneg hp.le ht.1, (mul_lt_mul_of_pos_left ht.2 hp).trans_eq he⟩
  refine ⟨fun x => mul_le_mul_of_nonneg_left ((hf _ ht').1 x) hp.le, ?_⟩
  intro w hw
  rw [ScaleTrace.jets, Pi.smul_apply, (hf _ ht').2 w hw, smul_zero]

theorem VelocityTrace.rescale {J : Set ℝ} {M : ℝ} {B : ℝ → ℝ}
    (hv : VelocityTrace S v J M B) (hp : 0 < a) (he : a*P = S) (hP : 0 < P) :
    VelocityTrace P (fun t => a • v (a*t)) J (a*M) (fun β => a*B β) := by
  obtain ⟨hc,hp₀,_,_,hm,hh,hu,hs⟩ := hv
  have ht : MapsTo (a * ·) (Icc 0 P) (Icc 0 S) :=
    fun _ h => ⟨mul_nonneg hp.le h.1, (mul_le_mul_of_nonneg_left h.2 hp.le).trans_eq he⟩
  let g : ℝ × Point → ℝ × Point := fun p => (a*p.1,p.2)
  have hg : Continuous g := (continuous_const.mul continuous_fst).prodMk continuous_snd
  have hmap : MapsTo g (Icc 0 P ×ˢ univ) (Icc 0 S ×ˢ univ) :=
    fun _ h => ⟨ht h.1, mem_univ _⟩
  have hc' : ContinuousOn (Function.uncurry (fun t => a • v (a*t)))
      (Icc 0 P ×ˢ (univ : Set Point)) := (hc.comp hg.continuousOn hmap).const_smul a
  have hm' (t : ℝ) (h : t ∈ Icc 0 P) (x : Point) : ‖(a • v (a*t)) x‖ ≤ a*M := by
    rw [Pi.smul_apply, norm_smul, Real.norm_eq_abs, abs_of_pos hp]
    exact mul_le_mul_of_nonneg_left (hm _ (ht h) x) hp.le
  refine ⟨hc',?_,?_,SmoothTrace.speed_terminal hP hc',hm',?_,?_,?_⟩
  · intro t h x k
    simp only [Pi.smul_apply, hp₀ _ (ht h) x k]
  · intro t h
    exact SmoothTrace.speed_le (hc'.comp_continuous (f := fun x => (t,x))
      (continuous_const.prodMk continuous_id) (fun _ => ⟨h, trivial⟩)) (hm' t h)
  · intro β hβ t h
    exact ScaleTrace.holder hp (hh _ hβ _ (ht h))
  · change TendstoUniformly _ (a • v (a*P)) _
    rw [he]
    exact ScaleTrace.uniform hp he hu
  · intro β hβ γ hγ hγβ
    change SmoothTrace.SeminormLimit P γ _ (a • v (a*P))
    rw [he]
    exact ScaleTrace.seminorm hp he (hs β hβ γ hγ hγβ)

namespace ScaleTrace

/-- The fields of a symmetric singularity, with the witnesses retained
as parameters so further conclusions can be made about this same pair. -/
def Trace (α S : ℝ) (f : Field) (χ : Path) (v : Velocity) (z : Field)
    (M : ℝ) (A B : ℝ → ℝ) : Prop :=
    BlowupAt α S f ∧ Function.Even f ∧
    Maximal α f χ v ∧ Diverges α χ S ∧
    (∀ t ∈ Icc 0 S, Function.Even (closeScalar S χ z t) ∧ Function.Odd (v t)) ∧
    VelocityTrace S v (Ioo 0 1) M B ∧
    ContDiff ℝ 1 z ∧ Periodic z ∧ TendstoUniformly χ z (𝓝[<] S) ∧
    TendstoUniformly (fun t => fderiv ℝ (χ t)) (fderiv ℝ z) (𝓝[<] S) ∧
    (∀ β ∈ Ioo 0 (α - 1), ∀ x y,
      dist (gradient z x) (gradient z y) ≤ A β * dist x y ^ β) ∧
    (∀ β ∈ Ioo 0 (α - 1), ∀ γ : ℝ, 0 ≤ γ → γ < β →
      SmoothTrace.SeminormLimit S γ (fun t => gradient (χ t)) (gradient z)) ∧
    (∀ x, z x ≤ z 0) ∧ ¬ CriticalAtZero α z ∧
    VelocityLaw α z (v S) ∧
    (∀ x, HasDerivWithinAt (fun t => closeScalar S χ z t x)
      (-(fderiv ℝ z x (v S x))) (Iic S) S) ∧
    (∀ W ∈ 𝓝 (0 : Point), ∀ L : ℝ≥0, ¬ LipschitzOnWith L (v S) W) ∧
    DivergesAtZero α S χ v ∧ Orders α S χ ∧ PhysicalOrders S v ∧
    FlatMaximum S χ ∧ (∀ t ∈ Ico 0 S, χ t 0 = f 0) ∧ z 0 = f 0 ∧ MatrixOrders S v

theorem Trace.prescribe {f : Field} {M : ℝ} {A B : ℝ → ℝ}
    (h : Trace α S f χ v z M A B) (ha : 1 < α) (hu : α < 2) {P : ℝ} (hp : 0 < P) :
    Trace α P ((S/P) • f) (fun t => (S/P) • χ (S/P*t)) (fun t => (S/P) • v (S/P*t))
      ((S/P) • z) (S/P*M) (fun β => S/P*A β) (fun β => S/P*B β) := by
  obtain ⟨hbl,hf,hm,hd,hs,hv,hz,pz,h₀,h₁,hh,hsem,hmax,hcrit,hl,
    _,_,_,ho,_,hflat,hvalue,hzval,_⟩ := h
  let a := S/P
  have hpos : 0 < a := div_pos hbl.2.1 hp
  have he : a*P = S := div_mul_cancel₀ _ hp.ne'
  let ψ : Path := fun t => a • χ (a*t)
  let u : Velocity := fun t => a • v (a*t)
  have hm' : Maximal α (a • f) ψ u := Rescale.maximal hpos hm
  have hd' : Diverges α ψ P := by
    have h' := (DatumScale.diverges_iff hpos α χ S).mpr hd
    rwa [show S/a = P by rw [div_eq_iff hpos.ne', mul_comm, he]] at h'
  have hb : BlowupAt α P (a • f) :=
    ⟨DatumScale.datum hpos hbl.1,hp,Rescale.lifetime_prescribed hbl.2.1 hp hbl.2.2.1,ψ,u,hm',hd'⟩
  have hsol (s : ℝ) (hs₀ : 0 < s) (hsP : s < P) : Solves α (a • f) s ψ u :=
    hm'.solves s hs₀ (((ENNReal.ofReal_lt_ofReal_iff hp).mpr hsP).trans_eq hb.2.2.1.symm)
  have hv' : VelocityTrace P u (Ioo 0 1) (a*M) (fun β => a*B β) := hv.rescale hpos he hp
  have h₀' : TendstoUniformly ψ (a • z) (𝓝[<] P) := ScaleTrace.uniform hpos he h₀
  have h₁' : TendstoUniformly (fun t => fderiv ℝ (ψ t)) (fderiv ℝ (a • z)) (𝓝[<] P) := by
    simp only [ψ, fderiv_const_smul_field]
    exact ScaleTrace.uniform hpos he h₁
  have hcrit' := ScaleTrace.not_critical hpos hcrit
  have ho' : Orders α P ψ := ho.rescale hpos he
  have hf' : FlatMaximum P ψ := hflat.rescale hpos he
  have hphys := ho'.physical ha hu.le hp hsol
  have hmat := hphys.matrix ha hu hp hsol (by
    filter_upwards [Ico_mem_nhdsLT hp] with t ht
    exact (hf' t ht).1)
  change Trace α P (a • f) ψ u (a • z) (a*M) (fun β => a*A β) (fun β => a*B β)
  refine ⟨hb,?_,hm',hd',?_,hv',hz.const_smul a,?_,h₀',h₁',?_,?_,?_,hcrit',?_,
    terminal_transport hp hsol hv' h₀' h₁',
    fun _ hW => terminal_not_lipschitz ha hu hp hsol hv' h₁' hcrit' hW,
    local_divergence ha hu hp hsol hv' h₁' hcrit',ho',hphys,hf',?_,?_,hmat⟩
  · intro x
    rw [Pi.smul_apply, Pi.smul_apply, hf x]
  · intro t ht
    have ht' : a*t ∈ Icc 0 S :=
      ⟨mul_nonneg hpos.le ht.1, (mul_le_mul_of_nonneg_left ht.2 hpos.le).trans_eq he⟩
    have hc : closeScalar P ψ (a • z) t = a • closeScalar S χ z (a*t) := by
      have he' : a*t < S ↔ t < P := by rw [← he, mul_lt_mul_iff_right₀ hpos]
      by_cases hlt : t < P <;> simp only [closeScalar, he', hlt, ite_true, ite_false, ψ]
    rw [hc]
    constructor
    · intro x
      rw [Pi.smul_apply, Pi.smul_apply, (hs _ ht').1 x]
    · intro x
      simp only [u, Pi.smul_apply, (hs _ ht').2 x, smul_neg]
  · intro x k
    rw [Pi.smul_apply, Pi.smul_apply, pz x k]
  · intro β hβ
    rw [ScaleTrace.derivative]
    exact ScaleTrace.holder hpos (hh β hβ)
  · intro β hβ γ hγ hγβ
    simp only [ψ, ScaleTrace.derivative]
    exact ScaleTrace.seminorm hpos he (hsem β hβ γ hγ hγβ)
  · intro x
    exact mul_le_mul_of_nonneg_left (hmax x) hpos.le
  · unfold u
    rw [he]
    exact Rescale.velocity_smul a hl
  · intro t ht
    have ht' : a*t ∈ Ico 0 S :=
      ⟨mul_nonneg hpos.le ht.1, (mul_lt_mul_of_pos_left ht.2 hpos).trans_eq he⟩
    simp only [ψ, Pi.smul_apply, hvalue _ ht']
  · rw [Pi.smul_apply, Pi.smul_apply, hzval]

end ScaleTrace

/-- Prescribe a positive lifespan while retaining the single maximal scalar
and velocity trajectory, its closed endpoint, the local obstructions, and
all three pairs of logarithmic orders. -/
theorem SymmetricSingularity.prescribe_all (h : SymmetricSingularity α S)
    (ha : 1 < α) (hu : α < 2) {P : ℝ} (hp : 0 < P) :
    SymmetricSingularity α P := by
  obtain ⟨f,hb,hf,χ,v,z,M,A,B,h'⟩ := h
  have htr : ScaleTrace.Trace α S f χ v z M A B := ⟨hb,hf,h'⟩
  obtain ⟨hb',hf',h''⟩ := htr.prescribe ha hu hp
  exact ⟨_,hb',hf',_,_,_,_,_,_,h''⟩

end GsqgSingular.StripLimit

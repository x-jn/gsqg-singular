/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.CausalObservedLimits
public import GsqgSingular.StripLimitMatrix

@[expose] public section

/-!
# Time distribution of the physical velocity differential

A maximum comparison controls the full derivative by minus curl.
The reverse bound holds for all matrices independently of the point.
The argument transfers the exact time powers, failure of weak time
bounds and a secondary lower logarithmic order.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace GsqgSingular.Causal.Observed.PeakRates

open StripLimit Terminal

variable {α S C r : ℝ} {v : Velocity} {χ : Path} {f : Field}

def matrixSecondary (S : ℝ) (v : Velocity) (t : ℝ) :=
  Real.log ((S-t) * ‖fderiv ℝ (v t) 0‖) / Real.sqrt (Real.log (S-t)⁻¹)

def curlSecondary (S : ℝ) (v : Velocity) (t : ℝ) :=
  Real.log ((S-t) * rotation (v t) 0) / Real.sqrt (Real.log (S-t)⁻¹)

def WeakFailure (S : ℝ) (r : ℝ) (F : ℝ → ℝ) : Prop :=
  ∀ B : ℝ, ∃ y > 0, B < volume.real {t ∈ Ico 0 S | y < F t} * y ^ r

theorem compare (ha : 1 < α) (hu : α < 2)
    (hs : ∀ s : ℝ, 0 < s → s < S → Solves α f s χ v)
    (hmax : ∀ t ∈ Ico 0 S, ∀ x, χ t x ≤ χ t 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Ico 0 S, 0 ≤ rotation (v t) 0 ∧
      ‖fderiv ℝ (v t) 0‖ ≤ C * rotation (v t) 0 := by
  obtain ⟨C,hC,h⟩ := maximum_fderiv ha hu
  refine ⟨C,hC,?_⟩
  intro t ht
  obtain ⟨s,hts,hsS⟩ := exists_between ht.2
  have hu' := hs s (ht.1.trans_lt hts) hsS
  have ht' : t ∈ Icc 0 s := ⟨ht.1,hts.le⟩
  have hθ := Lifetime.slice hu' ht'
  have hc := (EnergyUnique.velocity_slice hu' ht').continuous
  have he : Z α (χ t) = rotation (v t) 0 := Z_eq_rotation ha hu.le hθ hc (hu'.law _ ht')
  rw [← he]
  exact ⟨Z_nonneg ha hu hθ (hmax _ ht),(h _ hθ (hmax _ ht) _ hc (hu'.law _ ht')).2⟩

theorem continuous_gradient (hs : ∀ s : ℝ, 0 < s → s < S → Solves α f s χ v) :
    ContinuousOn (fun t => fderiv ℝ (v t) 0) (Ico 0 S) := by
  intro t ht
  obtain ⟨s,hts,hsS⟩ := exists_between ht.2
  have hc : ContinuousOn (fun t => fderiv ℝ (v t) 0) (Icc 0 s) :=
    (TorusFlow.of_solves (hs s (ht.1.trans_lt hts) hsS)).derivative.comp
      (continuousOn_id.prodMk continuousOn_const) (fun _ h => ⟨h,trivial⟩)
  apply (hc t ⟨ht.1,hts.le⟩).mono_of_mem_nhdsWithin
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hts)] with x hx h
  exact ⟨hx.1,le_of_lt h⟩

private theorem power_le {F G : ℝ → ℝ} (hc : ContinuousOn F (Ico 0 S))
    (hf : ∀ t ∈ Ico 0 S, 0 ≤ F t) (hg : ∀ t ∈ Ico 0 S, 0 ≤ G t)
    (hC : 0 < C) (h : ∀ t ∈ Ico 0 S, F t ≤ C * G t) (hr : 0 < r)
    (hG : IntegrableOn (fun t => G t ^ r) (Ico 0 S)) :
    IntegrableOn (fun t => F t ^ r) (Ico 0 S) := by
  have hpow : ContinuousOn (fun t => F t ^ r) (Ico 0 S) := hc.rpow_const fun _ _ => Or.inr hr.le
  apply Integrable.mono' (hG.const_mul (C^r)) (hpow.aestronglyMeasurable measurableSet_Ico)
  filter_upwards [ae_restrict_mem measurableSet_Ico] with t ht
  rw [Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg (hf t ht) _),
    ← Real.mul_rpow hC.le (hg t ht)]
  exact Real.rpow_le_rpow (hf t ht) (h t ht) hr.le

theorem integrability (hs : ∀ s : ℝ, 0 < s → s < S → Solves α f s χ v)
    (hC : 0 < C) (h : ∀ t ∈ Ico 0 S, ‖fderiv ℝ (v t) 0‖ ≤ C * rotation (v t) 0)
    (hr : 0 < r) :
    IntegrableOn (fun t => ‖fderiv ℝ (v t) 0‖ ^ r) (Ico 0 S) ↔
    IntegrableOn (fun t => |rotation (v t) 0| ^ r) (Ico 0 S) := by
  have hc := continuous_gradient hs
  have hz : ContinuousOn (fun t => |rotation (v t) 0|) (Ico 0 S) :=
    (Shear.continuous_curl.comp_continuousOn hc).abs
  exact ⟨power_le hz (fun _ _ => abs_nonneg _) (fun _ _ => norm_nonneg _)
    (by norm_num : (0:ℝ) < 2) (fun t _ => Shear.curl_le (fderiv ℝ (v t) 0)) hr,
    power_le hc.norm (fun _ _ => norm_nonneg _) (fun _ _ => abs_nonneg _) hC
      (fun t ht => (h t ht).trans (mul_le_mul_of_nonneg_left (le_abs_self _) hC.le)) hr⟩

theorem weak_failure (h : WeakFailure S r (fun t => |rotation (v t) 0|)) :
    WeakFailure S r (fun t => ‖fderiv ℝ (v t) 0‖) := by
  intro B
  have h₂ : 0 < (2:ℝ)^r := by positivity
  obtain ⟨y,hy,hB⟩ := h (B * 2^r)
  refine ⟨y/2,half_pos hy,?_⟩
  let E := {t ∈ Ico 0 S | y < |rotation (v t) 0|}
  let F := {t ∈ Ico 0 S | y/2 < ‖fderiv ℝ (v t) 0‖}
  have hEF : E ⊆ F := by
    intro t ht
    have h₁ : y < 2 * ‖fderiv ℝ (v t) 0‖ :=
      lt_of_lt_of_le ht.2 (Shear.curl_le (fderiv ℝ (v t) 0))
    exact ⟨ht.1,by linarith only [h₁]⟩
  have hfin : volume F ≠ ⊤ :=
    ((measure_mono (show F ⊆ Ico 0 S from fun _ ht => ht.1)).trans_lt measure_Ico_lt_top).ne
  have hm := measureReal_mono hEF hfin
  rw [Real.div_rpow hy.le (by norm_num),← mul_div_assoc,lt_div_iff₀ h₂]
  exact hB.trans_le (mul_le_mul_of_nonneg_right hm (Real.rpow_nonneg hy.le _))

private theorem shift_secondary {g z : ℝ → ℝ} {l : Filter ℝ} [NeBot l]
    (hd : Tendsto (g-z) l (𝓝 0)) (hz : liminf z l = 117/5) : liminf g l = 117/5 := by
  -- The positive finite value excludes both missing lower bounds
  -- and an unbounded set of eventual lower bounds.
  have hb : IsBoundedUnder (· ≥ ·) l z := by
    by_contra he
    have he' : {a | ∀ᶠ t in l, a ≤ z t} = ∅ :=
      Set.eq_empty_of_forall_notMem fun a h => he ⟨a,h⟩
    rw [liminf_eq,he',Real.sSup_empty] at hz
    norm_num at hz
  have hB : IsCoboundedUnder (· ≥ ·) l z := by
    by_contra he
    have he' : ¬ BddAbove {a | ∀ᶠ t in l, a ≤ z t} := by
      rintro ⟨c,hc⟩
      exact he ⟨c,fun _ h => hc h⟩
    rw [liminf_eq,csSup_of_not_bddAbove he',Real.sSup_empty] at hz
    norm_num at hz
  have h₁ := le_liminf_add hd.isBoundedUnder_ge hd.isBoundedUnder_le hb hB
  have h₂ := liminf_add_le hd.isBoundedUnder_ge hd.isBoundedUnder_le hb hB
  simp only [hd.liminf_eq,hd.limsup_eq,hz,zero_add,sub_add_cancel] at h₁ h₂
  exact le_antisymm h₂ h₁

theorem secondary (hS : 0 < S) (hC : 0 < C)
    (h : ∀ t ∈ Ico 0 S, ‖fderiv ℝ (v t) 0‖ ≤ C * rotation (v t) 0)
    (ho : PhysicalOrders S v) (hz : liminf (curlSecondary S v) (𝓝[<] S) = 117/5) :
    liminf (matrixSecondary S v) (𝓝[<] S) = 117/5 := by
  let d := fun t => Real.log ((S-t)*‖fderiv ℝ (v t) 0‖) - Real.log ((S-t)*rotation (v t) 0)
  have hb : ∀ᶠ t in 𝓝[<] S, -Real.log 2 ≤ d t ∧ d t ≤ Real.log C := by
    filter_upwards [Ico_mem_nhdsLT hS,ho.1.eventually_gt_atTop 0] with t ht hp
    have hs := sub_pos.mpr ht.2
    have h₁ : (S-t)*rotation (v t) 0 / 2 ≤ (S-t)*‖fderiv ℝ (v t) 0‖ := by
      have hw : rotation (v t) 0 ≤ 2 * ‖fderiv ℝ (v t) 0‖ :=
        (le_abs_self _).trans (Shear.curl_le (fderiv ℝ (v t) 0))
      linarith only [mul_le_mul_of_nonneg_left hw hs.le]
    have h₂ : (S-t)*‖fderiv ℝ (v t) 0‖ ≤ C*((S-t)*rotation (v t) 0) :=
      (mul_le_mul_of_nonneg_left (h t ht) hs.le).trans_eq (mul_left_comm _ _ _)
    have hd := div_pos hp (show (0:ℝ) < 2 by norm_num)
    have h₃ := Real.log_le_log hd h₁
    have h₄ := Real.log_le_log (hd.trans_le h₁) h₂
    rw [Real.log_div hp.ne' (by norm_num)] at h₃
    rw [Real.log_mul hC.ne' hp.ne'] at h₄
    unfold d
    constructor <;> linarith only [h₃,h₄]
  have ht : Tendsto (fun t => S - t) (𝓝[<] S) (𝓝[>] (0:ℝ)) := (Turn.remaining_map S).le
  refine shift_secondary ?_ hz
  refine (tendsto_bdd_div_atTop_nhds_zero (hb.mono fun _ h => h.1)
    (hb.mono fun _ h => h.2) (Turn.clock_top.comp ht)).congr' (Eventually.of_forall fun t => ?_)
  simp only [d,sub_div,Pi.sub_apply,matrixSecondary,curlSecondary,Function.comp_apply,Turn.clockLog]

end GsqgSingular.Causal.Observed.PeakRates

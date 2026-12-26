/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.StripLimitMaximum
public import GsqgSingular.StripLimitZPhysical
public import Mathlib.Topology.Algebra.Order.LiminfLimsup

@[expose] public section

/-!
# Exact logarithmic orders for the full velocity derivative

At a persistent scalar maximum, the ratio between the full derivative
norm and minus curl is bounded from both sides as the endpoint is
approached. Both logarithmic orders are therefore unchanged.
-/

noncomputable section
open Set Filter
open scoped Topology
namespace GsqgSingular.StripLimit
open Terminal

variable {α S : ℝ} {χ : Path} {v : Velocity} {f : Field}

def matrixRatio (S : ℝ) (v : Velocity) (t : ℝ) :=
  Real.log ‖fderiv ℝ (v t) 0‖ / Real.log (S - t)⁻¹

def MatrixOrders (S : ℝ) (v : Velocity) : Prop :=
  Tendsto (matrixRatio S v - curlRatio S v) (𝓝[<] S) (𝓝 0) ∧
  liminf (matrixRatio S v) (𝓝[<] S) = 1 ∧
  limsup (matrixRatio S v) (𝓝[<] S) = 25/16

private theorem shift_orders {g h : ℝ → ℝ} {l : Filter ℝ} [NeBot l]
    (hd : Tendsto (g - h) l (𝓝 0)) (hi : liminf h l = 1) (hs : limsup h l = 25/16) :
    liminf g l = 1 ∧ limsup g l = 25/16 := by
  -- Both nonzero real orders preclude empty sets of eventual bounds.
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
  have h₁ := le_liminf_add hd.isBoundedUnder_ge hd.isBoundedUnder_le hb hB.isCoboundedUnder_ge
  have h₂ := liminf_add_le hd.isBoundedUnder_ge hd.isBoundedUnder_le hb hB.isCoboundedUnder_ge
  have h₃ := le_limsup_add hB hb.isCoboundedUnder_le hd.isBoundedUnder_le hd.isBoundedUnder_ge
  have h₄ := limsup_add_le hd.isBoundedUnder_ge hd.isBoundedUnder_le hb.isCoboundedUnder_le hB
  rw [add_comm h (g - h)] at h₃
  simp only [hd.liminf_eq,hd.limsup_eq,hi,hs,zero_add,add_zero,sub_add_cancel] at h₁ h₂ h₃ h₄
  exact ⟨le_antisymm h₂ h₁,le_antisymm h₄ h₃⟩

theorem PhysicalOrders.matrix (ho : PhysicalOrders S v)
    (ha : 1 < α) (hu : α < 2) (hS : 0 < S)
    (hs : ∀ s : ℝ, 0 < s → s < S → Solves α f s χ v)
    (hm : ∀ᶠ t in 𝓝[<] S, ∀ x, χ t x ≤ χ t 0) : MatrixOrders S v := by
  let d := fun t => Real.log ‖fderiv ℝ (v t) 0‖ - Real.log (rotation (v t) 0)
  obtain ⟨C,hC,h⟩ := maximum_fderiv ha hu
  have hreg := regular_near_end hS hs
  have hb : ∀ᶠ t in 𝓝[<] S, -Real.log 2 ≤ d t ∧ d t ≤ Real.log C := by
    filter_upwards [hm,hreg,ho.1.eventually_gt_atTop 0,Ioo_mem_nhdsLT hS] with t hm' hr hp ht
    have ht' : 0 < S - t := sub_pos.mpr ht.2
    have hz : 0 < rotation (v t) 0 := pos_of_mul_pos_right hp ht'.le
    have h' := h _ hr.1 hm' _ hr.2.1.continuous hr.2.2.2
    have he : Z α (χ t) = rotation (v t) 0 := Z_eq_rotation ha hu.le hr.1
      hr.2.1.continuous hr.2.2.2
    rw [he] at h'
    have hd := div_pos hz (show (0:ℝ) < 2 by norm_num)
    have h₁ := Real.log_le_log hd h'.1
    have h₂ := Real.log_le_log (hd.trans_le h'.1) h'.2
    rw [Real.log_div hz.ne' (by norm_num)] at h₁
    rw [Real.log_mul hC.ne' hz.ne'] at h₂
    unfold d
    constructor <;> linarith only [h₁,h₂]
  have ht : Tendsto (fun t => S - t) (𝓝[<] S) (𝓝[>] (0:ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa using (tendsto_const_nhds (x := S)).sub
        (tendsto_id.mono_left (nhdsWithin_le_nhds : 𝓝[<] S ≤ 𝓝 S))
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact sub_pos.mpr ht
  have hlog : Tendsto (fun t => Real.log (S - t)⁻¹) (𝓝[<] S) atTop :=
    Real.tendsto_log_atTop.comp ht.inv_tendsto_nhdsGT_zero
  have hd : Tendsto (matrixRatio S v - curlRatio S v) (𝓝[<] S) (𝓝 0) := by
    refine (tendsto_bdd_div_atTop_nhds_zero (hb.mono fun _ h => h.1)
      (hb.mono fun _ h => h.2) hlog).congr' (Eventually.of_forall fun t => ?_)
    simp only [d,sub_div,Pi.sub_apply,matrixRatio,curlRatio]
  exact ⟨hd,shift_orders hd ho.2.1 ho.2.2.1⟩

end GsqgSingular.StripLimit

/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.OldFlowSupports
public import GsqgSingular.OldFieldRows
public import GsqgSingular.OldFieldLift

@[expose] public section

/-!
# A convex physical tube for the common propagator

The transverse radius for the signed wave comparison is l⁻³⁰. The
higher-order derivative estimates are available on the larger tube of
radius one quarter. Transported support lies in the former tube.
-/

noncomputable section
namespace GsqgSingular.OldFlow
open Set Real MovingFrame Scales FrameChain TorusFlow
open BareTangent (transported transported_mem)
set_option maxRecDepth 4096

variable {T₀ a S t l p q C K w₀ d E R r : ℝ}
    {M D : ℝ → Mat} {F : Frame T₀ M} {G : Frame T₀ D}
    {U V : Velocity} {x : Point}

def narrow (F : Frame T₀ M) (w₀ l R t : ℝ) :=
  OldField.rectangle (F.e t) (F.δ w₀ t * R) (F.δ w₀ t * (l⁻¹)^30)

theorem narrow_convex (F : Frame T₀ M) (w₀ l R t : ℝ) :
    Convex ℝ (narrow F w₀ l R t) := OldField.rectangle_convex _ _ _

theorem narrow_mem (hw : 0 < w₀) (ht : t ∈ Icc 0 T₀) :
    x ∈ narrow F w₀ l R t ↔ |(F.B w₀ t x).1| ≤ R ∧ |(F.B w₀ t x).2| ≤ (l⁻¹)^30 := by
  have hδ := F.δ_pos hw ht
  simp only [narrow,OldField.rectangle,mem_ofPred_eq,Frame.B,mat_smul,
    Prod.smul_fst,Prod.smul_snd,smul_eq_mul,abs_mul,abs_of_pos (inv_pos.mpr hδ),
    inv_mul_le_iff₀ hδ]

theorem narrow_subset (hw : 0 < w₀) (ht : t ∈ Icc 0 T₀) (hl : 4 ≤ l) :
    narrow F w₀ l R t ⊆ OldField.rectangle (F.e t) (F.δ w₀ t * R) (F.δ w₀ t / 4) := by
  have hδ := F.δ_pos hw ht
  have hl' : 0 < l := by linarith only [hl]
  have hi : l⁻¹ ≤ 1/4 := (inv_le_iff_one_le_mul₀ hl').mpr (by linarith only [hl])
  have h := (pow_le_of_le_one (inv_pos.mpr hl').le (hi.trans (by norm_num))
    (by decide : (30:ℕ) ≠ 0)).trans hi
  exact OldField.rectangle_mono le_rfl
    ((mul_le_mul_of_nonneg_left h hδ.le).trans_eq (by ring))

theorem Inside.narrow_ball (h : Inside F w₀ l a t x)
    (hw : 0 < w₀) (ht : t ∈ Icc 0 T₀) (hm : Margins K C l p) (hl : 1 < l)
    (hR : l^6 ≤ R) (hs : 2 * F.δ w₀ t * l^6 ≤ 1) :
    x ∈ narrow F w₀ l R t ∧ x ∈ Metric.closedBall (0:Point) 1 := by
  obtain ⟨hx,hy⟩ := h.rectangle hm hl
  have hi := inv_nonneg.mpr (zero_le_one.trans hl.le)
  have hi' := inv_le_one_of_one_le₀ hl.le
  have hv := pow_le_pow_of_le_one hi hi' (by decide : 30 ≤ 37)
  refine ⟨(narrow_mem hw ht).mpr ⟨hx.le.trans hR,hy.le.trans hv⟩,?_⟩
  rw [mem_closedBall_zero_iff]
  have h₀ := normE_upper (F.B w₀ t x)
  have h₁ : normE (F.B w₀ t x) ≤ 2*l^6 := by
    linarith only [hx,hy,h₀,pow_le_one₀ hi hi' (n := 37),one_le_pow₀ hl.le (n := 6)]
  rw [normE_B F hw ht,div_le_iff₀ (F.δ_pos hw ht)] at h₁
  exact (norm_le_normE x).trans (h₁.trans (by linarith only [hs]))

theorem Supports.transported_ball
    (h : Supports F w₀ l a S U (G.δ d) (allowance l)) (u : Regular S V)
    (hc : 0 ≤ E)
    (hf : ∀ t ∈ Icc 0 S, ∀ x, PV.radius (V t x-U t x) ≤ G.δ d t * E)
    (hb : S*E ≤ allowance l/2) (hd : 0 < d) (hr : 2*r ≤ allowance l/2)
    (hw : 0 < w₀) (hT : S ≤ T₀) (hm : Margins K C l p) (hl : 1 < l)
    (hR : l^6 ≤ R) (hs : ∀ t ∈ Icc 0 S, 2 * F.δ w₀ t * l^6 ≤ 1)
    (q : Icc 0 S) :
    transported u (Metric.closedBall 0 (d*r)) q ⊆ narrow F w₀ l R q ∧
    transported u (Metric.closedBall 0 (d*r)) q ⊆ Metric.closedBall 0 1 := by
  have hh (x : Point) (hx : x ∈ transported u (Metric.closedBall 0 (d*r)) q) :
      x ∈ narrow F w₀ l R q ∧ x ∈ Metric.closedBall (0:Point) 1 := by
    rw [transported_mem,mem_closedBall_zero_iff] at hx
    have h₀ : normE (flow u q (TorusFlow.start u) x) / G.δ d 0 ≤ allowance l/2 := by
      rw [Frame.δ,G.g_zero,div_one,div_le_iff₀ hd]
      exact (normE_le_norm _).trans (by linarith only [hx,mul_le_mul_of_nonneg_right hr hd.le])
    have h₁ := h.actual u q q.property.2 hc hf hb h₀
    have he : flow u (TorusFlow.start u) q (flow u q (TorusFlow.start u) x) = x :=
      (flow u (TorusFlow.start u) q).apply_symm_apply x
    change Inside F w₀ l a q (flow u (TorusFlow.start u) q _) at h₁
    rw [he] at h₁
    exact h₁.narrow_ball hw (Icc_subset_Icc_right hT q.property) hm hl hR (hs _ q.property)
  exact ⟨fun x hx => (hh x hx).1,fun x hx => (hh x hx).2⟩

end GsqgSingular.OldFlow
end

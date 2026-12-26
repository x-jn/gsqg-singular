/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.OldFlowWork
public import GsqgSingular.OldFlowForcing

@[expose] public section

/-!
# Endpoint estimates with normalized perturbations

Forward perturbations are measured in units of the stretch.
Backward perturbations are measured in units of the strip width.
Both estimates incur the comparison factor once.
-/

noncomputable section
namespace GsqgSingular.OldFlow
open Set MeasureTheory MovingFrame
set_option maxRecDepth 4096

variable {S a b m K w : ℝ} {x y : Point} {A : ℝ → Mat} {g : ℝ → ℝ}
    {Φ : ℝ → ℝ → Mat}

def TwoWay (Φ : ℝ → ℝ → Mat) (S K : ℝ) (g : ℝ → ℝ) : Prop :=
  ∀ u ∈ Icc 0 S, ∀ v ∈ Icc u S, opE (Φ u v) = opE (Φ v u) ∧
    opE (Φ u v) ≤ K * (g v / g u)

theorem TwoWay.forward (h : TwoWay Φ S K g) (ha : a ∈ Icc 0 S) (hb : b ∈ Icc a S)
    (hp : 0 < g a) : g a * opE (Φ b a) ≤ K * g b := by
  obtain ⟨he,he'⟩ := h a ha b hb
  rw [← he]
  exact (mul_le_mul_of_nonneg_left he' hp.le).trans_eq (by field_simp)

theorem TwoWay.backward (h : TwoWay Φ S K g) (ha : a ∈ Icc 0 S) (hb : b ∈ Icc a S)
    (hw : 0 < w) (hp : 0 < g b) :
    (w/g b) * opE (Φ a b) ≤ K * (w/g a) := by
  have hh := (h a ha b hb).2
  refine (mul_le_mul_of_nonneg_left hh (div_pos hw hp).le).trans_eq ?_
  rw [div_eq_mul_inv,div_eq_mul_inv,div_eq_mul_inv]
  calc
    _ = w * K * (g b)⁻¹ * g b * (g a)⁻¹ := by ring
    _ = _ := by rw [mul_assoc _ _ (g b),inv_mul_cancel₀ hp.ne']; ring

theorem scaled_endpoint {d e : ℝ} {P : Mat} (hd : 0 < d) (he : 0 < e)
    (hb : d * opE P ≤ K * e) (hx : normE (y - P x) ≤ K*e*m) :
    normE y / e ≤ K * (normE x / d + m) := by
  have h := (op_bound P).2 x
  have h₁ := mul_le_mul_of_nonneg_right hb (normE_nonneg x)
  have h₂ := normE_add (y-P x) (P x)
  rw [sub_add_cancel] at h₂
  have h₃ : normE (P x) ≤ K * e * (normE x / d) := by
    refine h.trans ?_
    rw [← mul_le_mul_iff_right₀ hd,← mul_assoc]
    exact h₁.trans_eq (by field_simp)
  rw [div_le_iff₀ he]
  exact (h₂.trans (add_le_add hx h₃)).trans_eq (by ring)

theorem Reach.forward (h : Reach (linearField A) g a x b y m)
    (hp : Fundamental A 0 S Φ) (hs : TwoWay Φ S K g)
    (ha : a ∈ Icc 0 S) (hb : b ∈ Icc 0 S)
    (ht : ∀ᵐ r, r ∈ Icc 0 S → traceless (A r)) (hg : ∀ r ∈ Icc 0 S, 0 < g r) :
    normE (y - Φ a b x) ≤ K*g b*m ∧
    normE y / g b ≤ K * (normE x / g a + m) := by
  have hsub : Icc a b ⊆ Icc 0 S := Icc_subset_Icc ha.1 hb.2
  have hd := h.defect hp ha hb hb ht (fun r hr => (hg r (hsub hr)).le)
    (fun r hr => hs.forward (b := b) (hsub hr) ⟨hr.2,hb.2⟩ (hg r (hsub hr)))
  rw [hp.initial _ hb] at hd
  exact ⟨hd,scaled_endpoint (hg _ ha) (hg _ hb)
    (by rw [(hs _ ha b ⟨h.time,hb.2⟩).1]; exact (hs.forward ha ⟨h.time,hb.2⟩ (hg _ ha))) hd⟩

theorem Reach.backward (h : Reach (linearField A) (fun t => w/g t) a x b y m)
    (hp : Fundamental A 0 S Φ) (hs : TwoWay Φ S K g)
    (ha : a ∈ Icc 0 S) (hb : b ∈ Icc 0 S)
    (ht : ∀ᵐ r, r ∈ Icc 0 S → traceless (A r)) (hg : ∀ r ∈ Icc 0 S, 0 < g r)
    (hw : 0 < w) :
    normE (x - Φ b a y) ≤ K*(w/g a)*m ∧
    normE x / (w/g a) ≤ K * (normE y / (w/g b) + m) := by
  have hsub : Icc a b ⊆ Icc 0 S := Icc_subset_Icc ha.1 hb.2
  have hd := h.defect hp ha hb ha ht (fun r hr => (div_pos hw (hg r (hsub hr))).le)
    (fun r hr => hs.backward (b := r) ha ⟨hr.1,(hsub hr).2⟩ hw (hg r (hsub hr)))
  rw [hp.initial _ ha] at hd
  have hswap : normE (Φ b a y - x) = normE (x-Φ b a y) := by
    have hneg (z : Point) : normE (-z) = normE z := by simp [normE,Stretch.length]
    rw [← neg_sub x,hneg]
  rw [hswap] at hd
  refine ⟨hd,scaled_endpoint (div_pos hw (hg _ hb)) (div_pos hw (hg _ ha)) ?_ hd⟩
  rw [← (hs _ ha b ⟨h.time,hb.2⟩).1]
  exact hs.backward ha ⟨h.time,hb.2⟩ hw (hg _ hb)

end GsqgSingular.OldFlow
end

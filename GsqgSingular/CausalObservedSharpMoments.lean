/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.CausalObservedSharpMass
public import GsqgSingular.CausalObservedSharp

@[expose] public section

/-!
# Terminal moment growth at the width of the older strip
-/

noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology Real ContDiff
namespace GsqgSingular.Causal.Observed.EndMap.Sharp

open Scales Terminal LayerScale SmoothStability SmoothLimit StripLimit

variable {α b first c C c' C' r R A D t P : ℝ} {g : Rows} {q : Profile}
  {u : ℕ → Velocity} {θ : ℕ → Path} {f : ℕ → Smooth}
  {p : Smooth} {χ : Path} {v : Velocity} {φ : ℕ → ℕ} {i j n : ℕ}

variable {p₀ : ℝ} {Z : Field}

theorem L_cross (hb : 0 < b) (n : ℕ) (h : L b n ≤ p₀) :
    ∃ i : ℕ, n ≤ i ∧ L b i ≤ p₀ ∧ p₀ < L b (i+1) := by
  have he : ∃ i, p₀ < L b (i+1) := by
    obtain ⟨N,hN⟩ := eventually_atTop.mp ((tendsto_L hb).eventually (eventually_gt_atTop p₀))
    exact ⟨N,hN _ (Nat.le_succ _)⟩
  refine ⟨Nat.find he,?_,?_,Nat.find_spec he⟩
  · by_contra! hl
    exact (Nat.find_spec he).not_ge
      (((L_strictMono hb).monotone (show Nat.find he + 1 ≤ n from hl)).trans h)
  cases hi : Nat.find he with
  | zero => exact ((L_strictMono hb).monotone (Nat.zero_le n)).trans h
  | succ j =>
    exact le_of_not_gt (Nat.find_min he (show j < Nat.find he by omega))

theorem Mass.moment_at_scale (h : Mass b Z) (hb : 0 < b) (hz : Measurable Z)
    (hi : ∀ p : ℝ, 0 < p → IntegrableOn (fun x => |Z x| ^ p) cell) :
    ∃ κ > 0, ∀ᶠ i in atTop, ∀ p : ℝ, L b i ≤ p →
      κ * H b (i+1) ≤ (∫ x in cell, |Z x| ^ p) ^ p⁻¹ := by
  obtain ⟨D,hD,κ,hκ,h⟩ := h
  have ht := ((tendsto_H hb).const_mul_atTop hκ).comp (tendsto_add_atTop_nat 1)
  refine ⟨Real.exp (-D)*κ,mul_pos (Real.exp_pos _) hκ,?_⟩
  filter_upwards [h,ht.eventually_ge_atTop 1] with i h' hK
  intro p hp
  have hp' := (L_pos b i).trans_le hp
  rw [mul_assoc]
  apply scalar_power_low_scaled hp' (mul_pos hκ (H_pos _ _)) hz (hi p hp')
  exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hp (neg_nonpos.mpr hD.le))).trans
    (h' _ hK le_rfl)

theorem Mass.moments (h : Mass b Z) (hb : 0 < b) (hz : Measurable Z)
    (hi : ∀ p : ℝ, 0 < p → IntegrableOn (fun x => |Z x| ^ p) cell) :
    ∃ K > 0, (∀ᶠ p : ℝ in atTop,
      K * Real.exp ((25/9) * (Real.log p)^2) ≤ (∫ x in cell, |Z x| ^ p) ^ p⁻¹) ∧
      ∃ᶠ p : ℝ in atTop,
      K * Real.exp ((625/144) * (Real.log p)^2) ≤ (∫ x in cell, |Z x| ^ p) ^ p⁻¹ := by
  obtain ⟨κ,hκ,h'⟩ := h.moment_at_scale hb hz hi
  obtain ⟨n,hn⟩ := eventually_atTop.mp h'
  refine ⟨κ * Real.exp (-(25/9:ℝ) * b^2),mul_pos hκ (Real.exp_pos _),?_,?_⟩
  · filter_upwards [eventually_ge_atTop (L b n)] with p hp
    obtain ⟨i,hi,hlo,hhi⟩ := L_cross hb n hp
    rw [mul_assoc,← Real.exp_add]
    refine le_trans ?_ (hn i hi p hlo)
    apply mul_le_mul_of_nonneg_left _ hκ.le
    have hlog := Real.log_le_log (L_pos b i) hlo
    have hm := Real.log_le_log ((L_pos b i).trans_le hlo) hhi.le
    rw [H,Real.exp_le_exp]
    linarith only [pow_le_pow_left₀ ((log_L_pos hb i).le.trans hlog) hm 2]
  rw [Filter.Frequently]
  intro he
  obtain ⟨i,hi,hp⟩ := ((eventually_ge_atTop n).and ((tendsto_L hb).eventually he)).exists
  apply hp
  rw [mul_assoc,← Real.exp_add]
  refine le_trans ?_ (hn i hi _ le_rfl)
  apply mul_le_mul_of_nonneg_left _ hκ.le
  rw [H,Real.exp_le_exp,log_L_succ]
  exact le_of_eq (by ring)

theorem Strong.mass (h : Strong b P v) (hb : 0 < b) (hP : 0 < P)
    (he : Envelope b P v) (hv : TendstoUniformly v (v P) (𝓝[<] P)) :
    Mass b (rotation (v P)) := by
  apply h.2.mass hb
  intro p hp
  obtain ⟨_,hi⟩ := uniform_moments hb he hP hv hp
  exact (rotation_power hp (hi P (right_mem_Icc.mpr hP.le)).1).1

theorem Strong.tails (h : Strong b P v) (hb : 0 < b) (hP : 0 < P)
    (he : Envelope b P v) (hv : TendstoUniformly v (v P) (𝓝[<] P)) :
    ∃ C > 0, (∀ᶠ l : ℝ in atTop, tailLevel C (3/5) l ≤
      volume.real {x ∈ cell | 2*l < rotation (v P) x}) ∧
    ∃ᶠ l : ℝ in atTop, tailLevel C (12/25) l ≤
      volume.real {x ∈ cell | 2*l < rotation (v P) x} :=
  (h.mass hb hP he hv).tails hb

theorem Strong.moments (h : Strong b P v) (hb : 0 < b) (hP : 0 < P)
    (he : Envelope b P v) (hv : TendstoUniformly v (v P) (𝓝[<] P)) :
    ∃ K > 0, (∀ᶠ p : ℝ in atTop,
      K * Real.exp ((25/9) * (Real.log p)^2) ≤ (∫ x in cell, |rotation (v P) x| ^ p) ^ p⁻¹) ∧
      ∃ᶠ p : ℝ in atTop,
      K * Real.exp ((625/144) * (Real.log p)^2) ≤ (∫ x in cell, |rotation (v P) x| ^ p) ^ p⁻¹ := by
  apply (h.mass hb hP he hv).moments hb
    (Shear.continuous_curl.measurable.comp (measurable_fderiv ℝ (v P)))
  intro p hp
  obtain ⟨_,hi⟩ := uniform_moments hb he hP hv hp
  exact (rotation_power hp (hi P (right_mem_Icc.mpr hP.le)).1).1

end GsqgSingular.Causal.Observed.EndMap.Sharp

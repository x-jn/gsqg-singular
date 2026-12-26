/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.OldFieldDefect
public import GsqgSingular.OldFieldLoss
public import GsqgSingular.OldFieldSplit

@[expose] public section

/-!
# Velocity and derivative comparison for the actual row, with or without its child

The profile comparison is in scaled coordinates. Heights, widths,
amplitudes, the old field and the younger scalar are all taken from
the same trial. The base threshold is uniform in the truncation,
observation point, time, and number of rows.
-/

noncomputable section
open Real Set Filter
namespace GsqgSingular.OldField
open LayerScale Scales FrameChain FiniteHistory TrialYoung TrialWidths Synthesis MovingFrame
open TrialUpdate (Trials)
open Causal.Observed (speed cutoff cutoff_pos comparison comparison_pos accuracy matrix)
open Causal.Exterior (box mem_box_iff)

variable {α b c C c' C' first B t m Y : ℝ} {i n : ℕ}
  {W : ℕ → Schauder.Window} {z : Trials W α b first c C} {y : ℕ → Stage b}

theorem row_clock (hf : 0 < first) (hg : Growth b c' C' n (lengths y))
    (he : ∀ j ≤ n, Schauder.amplitude z j = amplitude α b first (lengths y) j)
    (hi : i ≤ n) (ht : t ∈ Icc 0 (T b)) :
    Schauder.amplitude z i * (width b first (lengths y) i t)^(-α) =
      rate α b (lengths y) i t := by
  rw [he i hi]
  exact LayerScale.clock α hf (fun j hj =>
    hg.pos (by omega) (right_mem_Icc.mpr (T_pos b).le)) (fun j hj => hg.pos (by omega) ht)

theorem trial_defect (ha : 1 < α) (hu : α < 2) (hc : 0 < c) (hm : 1 ≤ m)
    (C C' P Y : ℝ) (p : ℕ) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ b : ℝ in atTop,
      ∀ first : ℝ, 0 < first → L b 0 ^ (-P) ≤ first ^ α →
      ∀ (W : ℕ → Schauder.Window) (z : Trials W α b first c C) (B : ℝ) (n : ℕ)
        (y : ℕ → Stage b) {c' R S : ℝ},
        Growth b c' C' n (lengths y) →
        (∀ j ≤ n, Schauder.amplitude z j = amplitude α b first (lengths y) j) →
        S ≤ T b → 1 ≤ R → ∀ i, i+1 ≤ n → PlateauPrefix ha hu B n z y i R S →
        ∀ t ∈ Icc 0 S,
        let q := Q b (i+1)
        let δ := width b first (lengths y) (i+1) t
        let e := (y i).F.e t
        let μ := rate α b (lengths y) (i+1) t
        let f := FiniteHistory.strip ha hu.le B (T_pos b) n z (i+1) t
        ∀ {M : Mat} {V : Point → Point} {W' F G : Field} {r ξ : ℝ},
        ‖matrix ha hu.le B (T_pos b) n z i t - M‖ ≤ 2*FirstStretch.error (L b i) →
        (V = speed ha hu.le B (T_pos b) n z (i+1) t ∨ V = rowVelocity ha hu B n z y (i+1) t) →
        Profile δ (comparison α b i) (accuracy m b i) e f W' →
        Uniform 1 F → Uniform Y G → |r| ≤ 1 → 0 ≤ ξ →
        (∀ x ∈ Metric.closedBall (0 : Point) (comparison α b i), |W' x - F x - r*G x| ≤ ξ) →
        ∀ x : Point, ‖x‖ ≤ q^p → |x.2| ≤ 1/4 →
        let U := scaled δ e M V
        let E := (q⁻¹)^510 + μ*D*ξ
        ‖U x - μ • (safe α F x + r • safe α G x)‖ ≤ E ∧
        ‖fderiv ℝ U x - μ • (fderiv ℝ (safe α F) x + r • fderiv ℝ (safe α G) x)‖ ≤ E := by
  obtain ⟨A,B₀,C₀,D,hA,hB,hC,hD,hlin⟩ := physical_linearization ha hu
  have ha' := zero_lt_one.trans ha
  refine ⟨D,hD,?_⟩
  filter_upwards [eventually_ge_atTop 1,eventually_room ha hu p,
    eventually_width ha' P C',eventually_tail ha' hc C P,eventually_costs ha hu hm p,
    eventually_Q 16,eventually_Q (lossFactor A B₀ C₀ D Y)] with b hb hroom hw htail hcost hq hk
  intro first hf hfloor W z B n y c' R S hg he hT hR i hi hp t ht q δ e μ f M V W' F G r ξ
    hM hV hw' hF hG hr hξ hloc x hx hy U E
  have ht' := Icc_subset_Icc_right hT ht
  have hs := hw first hf hfloor hg
  have hi' := Nat.le_of_succ_le hi
  have hμ : Schauder.amplitude z (i+1) * δ^(-α) = μ := row_clock hf hg he hi ht'
  have hcost' := hcost i
  obtain ⟨hl,_⟩ := prefix_layers ha hu hb hf hg hs he hT hR (hroom R) hi' hp ht
  obtain ⟨g,hg₁,hg₂,hg₃,hg₄⟩ := trial_split ha hu hf hg (htail first hfloor W z n) he hi ht' hV
  have hΔ := positive hg hf (Nat.succ_le_succ hi) ht'
  have hh := ((div_le_iff₀ hl.positive).mpr (hs i hi' t ht')).trans hcost'.separated
  have hq₁ : 1 ≤ q := one_le_Q _ _
  have hp₁ := one_le_pow₀ hq₁ (n := p)
  have hp₀ := zero_lt_one.trans_le hp₁
  have hbox : x ∈ box (q^p) := by
    rw [mem_box_iff]
    rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,max_le_iff] at hx
    constructor <;> linarith only [hx.1,hx.2,hp₀]
  have hx' : ‖x‖ ≤ comparison α b i /2 := hx.trans (by linarith only [hcost'.room])
  have ha₀ : 0 ≤ Schauder.amplitude z (i+1) := (lower_pos hf).le.trans (z.2 (i+1)).property.1
  rw [matrix_old ha hu.le B n z i ht'] at hM
  obtain ⟨hv,hj⟩ := hlin hl hp₀ hΔ (cutoff_pos α b (i+1)) ((y (i+1)).F.unit t ht')
    hg₁ hg₂ hg₃ (reserve_room (hq (i+1)) hp₁ hl.positive hh) hM hw' ha₀ hbox hx' hy
    hF hG hξ hloc
  rw [hμ] at hv hj
  unfold U
  rw [hg₄]
  have hμ₀ : 0 ≤ μ := (mul_nonneg ha₀ (Real.rpow_nonneg hw'.scale.le (-α))).trans_eq hμ
  have h₅ : H b (i+1) ≤ q^5 :=
    (H_le_Q_cube b (i+1)).trans (pow_le_pow_right₀ hq₁ (by decide))
  have hH : 8*H b i ≤ 8*q^5 :=
    mul_le_mul_of_nonneg_left
      (((H_strictMono (zero_lt_one.trans_le hb)).monotone (Nat.le_succ i)).trans h₅) (by norm_num)
  have hJ : 8*H b (i+2) ≤ 8*q^5 :=
    mul_le_mul_of_nonneg_left (height_le b (i+1)) (by norm_num)
  have hw₅ : μ ≤ 4*q^5 :=
    (rate_le ha' hu.le hg (Nat.le.step hi) ht').trans
      (mul_le_mul_of_nonneg_left h₅ (by norm_num))
  have hJ₀ := mul_nonneg (by norm_num : (0:ℝ) ≤ 8) (H_pos b (i+2)).le
  have hη := mul_le_mul_of_nonneg_left hcost'.old (by norm_num : (0:ℝ) ≤ 2)
  have hv₀ := Real.rpow_nonneg (comparison_pos α b i).le (1-α)
  have hbound (r₀ : ℝ) := reserve_loss (x := r₀) hq₁ hp₁ hA.le hB.le hC.le hD.le hG.nonneg hr hξ
    hl.rate hJ₀ hμ₀ hH hJ hw₅ hη hh hcost'.child hcost'.compare hv₀ hcost'.tail
  refine ⟨hv.trans (hbound ‖x‖ (norm_nonneg _) hx (hk (i+1))), hj.trans ?_⟩
  simpa only [mul_one] using hbound 1 zero_le_one hp₁ (hk (i+1))

end GsqgSingular.OldField
end

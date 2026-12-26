/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.TrialBarrier
public import GsqgSingular.TrialSource

@[expose] public section

/-!
# Exactly when the exterior source has positive mass
-/

noncomputable section
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 700000
open Set
namespace GsqgSingular.YoungStrip

open Filter MeasureTheory Scales
open TrialUpdate (Trials)
open TrialYoung (initialData movingData younger translated mass tail rect)
open FrameChain (Stage)
open scoped Topology Real

namespace Origin

local instance : (volume : Measure Point).IsAddHaarMeasure := by
  rw [Measure.volume_eq_prod]
  infer_instance

variable {α b δ c C γ : ℝ} {n i : ℕ} {W : ℕ → Schauder.Window}

theorem rect_nhds {R r : ℝ} (hR : 0 < R) (hr : 0 < r) :
    ∀ᶠ x in 𝓝 (0 : Point), x ∈ rect R r := by
  have h₁ : Continuous (fun x : Point => |x.1|) := continuous_fst.abs
  have h₂ : Continuous (fun x : Point => |x.2|) := continuous_snd.abs
  have h₃ : |(0:Point).1| < R := by simpa using hR
  have h₄ : |(0:Point).2| < r := by simpa using hr
  filter_upwards [h₁.continuousAt.eventually (gt_mem_nhds h₃),
    h₂.continuousAt.eventually (gt_mem_nhds h₄)] with x hx hy
  change |x.1| < R at hx
  change |x.2| < r at hy
  exact (TrialYoung.rect_mem _).mpr ⟨hx.le,hy.le⟩

theorem cut {R r : ℝ} {f : Field} (hR : 0 < R) (hr : 0 < r)
    (hf : Continuous f) (h : ∀ x, |f x| ≤ f 0) :
    0 < (∫ x, |TrialYoung.restrict R r f x|) ↔ 0 < f 0 := by
  constructor
  · intro hi
    by_contra! hn
    have hz : f = 0 := funext fun x => abs_nonpos_iff.mp ((h x).trans hn)
    have he : TrialYoung.restrict R r f = 0 := by
      rw [hz]
      simp [TrialYoung.restrict]
    simp [he] at hi
  intro hh
  refine (integral_pos_iff_support_of_nonneg (fun x => abs_nonneg _)
    (TrialYoung.restrict_integrable R r hf).abs).mpr ?_
  apply volume.measure_pos_of_mem_nhds (x:=(0:Point))
  filter_upwards [rect_nhds hR hr,hf.continuousAt.eventually_ne hh.ne'] with x hx hne
  change |TrialYoung.restrict R r f x| ≠ 0
  rw [TrialYoung.restrict,indicator_of_mem hx]
  exact (abs_pos.mpr hne).ne'

theorem mass_pos (hδ : 0 < δ) (n i : ℕ) (z : Trials W α b δ c C) :
    0 < mass n i z ↔ i < n := by
  unfold mass tail
  constructor
  · intro h
    by_contra! hn
    simp [Nat.sub_eq_zero_of_le hn] at h
  intro hi
  exact Finset.sum_pos (fun j _ => (LayerScale.lower_pos hδ).trans_le
    (z.2 (i+j+1)).property.1) ⟨0,Finset.mem_range.mpr (by omega)⟩

variable (ha : 1 < α) (hu : α < 2) (hδ : 0 < δ)
    (hW : ∀ j, (0 : Point) ∈ (W j).plateau)

include hW

theorem center (B : ℝ) (n i : ℕ) (z : Trials W α b δ c C) (t : Icc 0 (T b)) :
    younger ha hu.le B n z i t 0 = mass n i z := by
  have h := TrialUpdate.strip_at_zero (B:=B) (n:=n) (x:=z) ha hu hW t.property
  simp only [younger,tail,mass,h,mul_one]

include hδ

theorem initial_pos (hγ : 0 < γ) (B : ℝ) (n : ℕ)
    (z : Trials W α b δ c C) (t : Icc 0 (T b)) :
    0 < (∫ x, |initialData ha hu.le B n γ z t x|) ↔ 0 < n := by
  have hc : Continuous (younger ha hu.le B n z 0 t) :=
    TrialYoung.younger_continuous ha hu.le B n 0
      (z:=fun _ : Point => z) (t:=fun _ => t) continuous_const continuous_const continuous_id
  have h₀ := center ha hu hW B n 0 z t
  have hm (x : Point) : |younger ha hu.le B n z 0 t x| ≤ younger ha hu.le B n z 0 t 0 := by
    have h := TrialYoung.younger_range ha hu.le hδ B n z 0 t x
    rw [h₀,abs_of_nonneg h.1]
    exact h.2
  rw [initialData,cut Real.pi_pos (by positivity : 0 < 2*γ*δ) hc hm,h₀,mass_pos hδ]

/-- The layer with index i+1 is the current one. The younger input is
nontrivial precisely when at least one layer strictly beyond it is
included in the finite truncation. -/
theorem moving_pos (B : ℝ) (n i : ℕ) (z : Trials W α b δ c C) (p : Stage b)
    (t : Icc 0 (T b)) :
    0 < (∫ x, |movingData ha hu.le B n i z p t x|) ↔ i+1 < n := by
  have hc := TrialYoung.translated_continuous ha hu.le B n i z p t
  have h₀ : translated ha hu.le B n i z p t 0 =
      p.F.δ (w b i) t ^ (-α) * mass n (i+1) z := by
    rw [translated,map_zero,center ha hu hW]
  have hm (x : Point) :
      |translated ha hu.le B n i z p t x| ≤ translated ha hu.le B n i z p t 0 := by
    rw [h₀]
    exact TrialYoung.moving_bound ha hu.le B n hδ i z p t x
  have hp := Real.rpow_pos_of_pos (p.F.δ_pos (w_pos b i) t.property) (-α)
  rw [movingData,cut (Q_pos _ _) (TrialYoung.radius_pos _ _) hc hm,h₀,
    mul_pos_iff_of_pos_left hp,mass_pos hδ]

theorem moving_positive (B : ℝ) {n i : ℕ} (hn : i+1 < n) (z : Trials W α b δ c C)
    (p : Stage b) (t : Icc 0 (T b)) :
    let f := movingData ha hu.le B n i z p t
    (∀ x, 0 ≤ f x) ∧ (∀ᶠ x in 𝓝 (0 : Point), 0 < f x) := by
  intro f
  have hp := Real.rpow_pos_of_pos (p.F.δ_pos (w_pos b i) t.property) (-α)
  let R := Q b (i+1)
  let r := TrialYoung.radius b (i+1)
  have he : f = (TrialYoung.rect R r).indicator (translated ha hu.le B n i z p t) := rfl
  rw [he]
  constructor
  · intro x
    by_cases hx : x ∈ TrialYoung.rect R r
    · rw [indicator_of_mem hx,translated]
      exact mul_nonneg hp.le (TrialYoung.younger_range ha hu.le hδ B n z (i+1) t _).1
    exact le_of_eq (indicator_of_notMem hx _).symm
  have h₀ : 0 < translated ha hu.le B n i z p t 0 := by
    rw [translated,map_zero,center ha hu hW]
    exact mul_pos hp ((mass_pos hδ _ _ _).mpr hn)
  have hc := TrialYoung.translated_continuous ha hu.le B n i z p t
  filter_upwards [rect_nhds (Q_pos b (i+1)) (TrialYoung.radius_pos b (i+1)),
    hc.continuousAt.eventually (lt_mem_nhds h₀)] with x hx hpos
  rw [indicator_of_mem hx]
  exact hpos

end Origin
end GsqgSingular.YoungStrip


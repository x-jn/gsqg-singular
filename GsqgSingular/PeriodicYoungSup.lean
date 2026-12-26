/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.PeriodicYoungGrid

@[expose] public section

/-!
# Supremum before lattice summation

The time interval and the complex target are both nonempty. Each
supremum is proved finite before use. The estimates include every point
of the closed target, and not just a.e. values or compact subdomains.
-/

noncomputable section
open Set Real MeasureTheory Filter
open scoped Topology
namespace GsqgSingular.PeriodicYoung

abbrev Family := ℝ → ℤ → ℂ → ℂ

def values (T : ℝ) (F : Family) (j : ℤ) : Set ℝ :=
  {v | ∃ t ∈ Icc (0:ℝ) T, ∃ Y ∈ target, v = ‖F t j Y‖ + ‖deriv (F t j) Y‖}

def peak (T : ℝ) (F : Family) (j : ℤ) := sSup (values T F j)

def series (m N : ℕ) (l T : ℝ) (F : Family) (j : ℤ) :=
  weight m N l j * peak T F j

def modes (α δ : ℝ) (f : Path) : Family := fun t => mode α δ (f t)

variable {l a δ T α B : ℝ} {N : ℕ} {F : Family} {f g : Path}

theorem values_nonempty (hT : 0 ≤ T) (F : Family) (j : ℤ) : (values T F j).Nonempty :=
  ⟨_,0,⟨le_rfl,hT⟩,(1:ℝ),target_real (by norm_num) (by norm_num),rfl⟩

theorem peak_spec (hT : 0 ≤ T) {j : ℤ}
    (h : ∀ t ∈ Icc (0:ℝ) T, ∀ Y ∈ target,
      ‖F t j Y‖ + ‖deriv (F t j) Y‖ ≤ B) :
    BddAbove (values T F j) ∧ 0 ≤ peak T F j ∧ peak T F j ≤ B ∧
      ∀ t ∈ Icc (0:ℝ) T, ∀ Y ∈ target, ‖F t j Y‖ + ‖deriv (F t j) Y‖ ≤ peak T F j := by
  have hu : ∀ v ∈ values T F j, v ≤ B := by
    rintro _ ⟨t,ht,Y,hy,rfl⟩
    exact h t ht Y hy
  have hb : BddAbove (values T F j) := ⟨B,hu⟩
  refine ⟨hb,?_,csSup_le (values_nonempty hT F j) hu,fun t ht Y hy =>
    le_csSup hb ⟨t,ht,Y,hy,rfl⟩⟩
  obtain ⟨v,hv⟩ := values_nonempty hT F j
  refine le_trans ?_ (le_csSup hb hv)
  obtain ⟨t,ht,Y,hy,rfl⟩ := hv
  positivity

theorem series_le (ha : 0 < a) (hl : a ≤ l) (hn : 0 < N) (he : δ * N = l)
    (hδ : 0 < δ) (hd : δ ≤ 1) (hT : 0 ≤ T) (m : ℕ) (hB : 0 ≤ B)
    (h : ∀ t ∈ Icc (0:ℝ) T, ∀ j : ℤ, ∀ Y ∈ target,
      ‖F t j Y‖ + ‖deriv (F t j) Y‖ ≤ B * decay δ j) :
    (∀ j, BddAbove (values T F j)) ∧ Summable (series m N l T F) ∧
      (∑' j, series m N l T F j) ≤ B * (cost a m * (66/δ)) := by
  have hv (j : ℤ) := peak_spec (F:=F) (j:=j) hT (fun t ht => h t ht j)
  have hw (j : ℤ) : 0 ≤ weight m N l j := by unfold weight; positivity
  obtain ⟨hs,hs'⟩ := grid_cost ha hl hn he hδ hd m
  have hu (j : ℤ) : series m N l T F j ≤ B * (weight m N l j * decay δ j) :=
    (mul_le_mul_of_nonneg_left (hv j).2.2.1 (hw j)).trans_eq (by ring)
  have ht := (hs.mul_left B).of_nonneg_of_le
    (fun j => mul_nonneg (hw j) (hv j).2.1) hu
  refine ⟨fun j => (hv j).1,ht,(ht.tsum_le_tsum hu (hs.mul_left B)).trans ?_⟩
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left hs' hB

def operatorBound (α a δ : ℝ) (m : ℕ) := 65 * price α δ * (cost a m * (66/δ))

theorem operatorBound_pos (hα : 1 < α) (hu : α < 2) (ha : 0 < a) (hδ : 0 < δ)
    (m : ℕ) : 0 < operatorBound α a δ m :=
  mul_pos (mul_pos (by norm_num) (price_pos hα hu hδ))
    (mul_pos (cost_pos ha _) (by positivity))

theorem modes_le (hα : 1 < α) (hu : α < 2)
    (ha : 0 < a) (hl : a ≤ l) (hn : 0 < N) (he : δ * N = l)
    (hδ : 0 < δ) (hd : δ ≤ 1) (hT : 0 ≤ T) (m : ℕ) (hB : 0 ≤ B)
    (hi : ∀ t ∈ Icc 0 T, IntegrableOn (f t) (source δ))
    (hb : ∀ t ∈ Icc 0 T, size δ (f t) ≤ B) :
    (∀ j, BddAbove (values T (modes α δ f) j)) ∧
    Summable (series m N l T (modes α δ f)) ∧
    (∑' j, series m N l T (modes α δ f) j) ≤ operatorBound α a δ m * B := by
  have hp := price_pos hα hu hδ
  have ht (t : ℝ) (ht : t ∈ Icc 0 T) (j : ℤ) (Y : ℂ) (hy : Y ∈ target) :
      ‖modes α δ f t j Y‖ + ‖deriv (modes α δ f t j) Y‖ ≤
      65 * price α δ * B * decay δ j :=
    (mode_deriv_bound hα hu hδ hd (hi t ht) j hy).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hb t ht) (by positivity))
        (exp_pos _).le)
  obtain ⟨h₁,h₂,h₃⟩ := series_le ha hl hn he hδ hd hT m (by positivity) ht
  exact ⟨h₁,h₂,h₃.trans_eq (by unfold operatorBound; ring)⟩

theorem modes_sub_le (hα : 1 < α) (hu : α < 2)
    (ha : 0 < a) (hl : a ≤ l) (hn : 0 < N) (he : δ * N = l)
    (hδ : 0 < δ) (hd : δ ≤ 1) (hT : 0 ≤ T) (m : ℕ) (hB : 0 ≤ B)
    (hi : ∀ t ∈ Icc 0 T, IntegrableOn (f t) (source δ))
    (hj : ∀ t ∈ Icc 0 T, IntegrableOn (g t) (source δ))
    (hb : ∀ t ∈ Icc 0 T, size δ (f t-g t) ≤ B) :
    (∀ j, BddAbove (values T (modes α δ f - modes α δ g) j)) ∧
    Summable (series m N l T (modes α δ f - modes α δ g)) ∧
    (∑' j, series m N l T (modes α δ f - modes α δ g) j) ≤ operatorBound α a δ m * B := by
  have hm (j : ℤ) : values T (modes α δ f - modes α δ g) j =
      values T (modes α δ (f-g)) j := by
    ext v
    simp only [values,mem_ofPred_eq,modes,Pi.sub_apply]
    refine exists_congr fun t => and_congr_right fun ht => exists_congr fun Y =>
      and_congr_right fun hy => ?_
    have hh := mode_sub hα hu hδ hd (hi t ht) (hj t ht) j (target_subset hy)
    simp only [hh.deriv_eq,hh.eq_of_nhds,Pi.sub_apply]
  have hv := modes_le hα hu ha hl hn he hδ hd hT m hB
    (f:=f-g) (fun t ht => (hi t ht).sub (hj t ht)) hb
  have heq : series m N l T (modes α δ f - modes α δ g) =
      series m N l T (modes α δ (f-g)) := by
    funext j
    simp only [series,peak,hm]
  simpa only [heq,hm] using hv

theorem size_of_amplitude (hδ : 0 < δ) {g : Field}
    (h : ∀ᵐ q ∂volume.restrict (source δ), |g q| ≤ B) :
    size δ g ≤ B * (π/2 * δ) := by
  have : IsFiniteMeasure (volume.restrict (source δ)) :=
    isFiniteMeasure_restrict.mpr isCompact_Icc.measure_ne_top
  have ht : (∫ q in source δ, ‖g q‖) ≤ B * (volume.restrict (source δ)).real univ := by
    have hh : ∀ᵐ q ∂volume.restrict (source δ), ‖‖g q‖‖ ≤ B := by
      simpa [Real.norm_eq_abs] using h
    simpa only [Real.norm_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))] using
      norm_integral_le_of_norm_le_const hh
  rwa [size,← source_area hδ,← measureReal_restrict_apply_univ]

def amplitudeCost (α a : ℝ) (m : ℕ) :=
  2145 * π * Riesz.complexConstant α * cost a m

theorem amplitudeCost_pos (hα : 1 < α) (hu : α < 2) (ha : 0 < a) (m : ℕ) :
    0 < amplitudeCost α a m := by
  have hp := Riesz.complexConstant_pos hα hu
  have hc := cost_pos ha m
  unfold amplitudeCost
  positivity

theorem modes_amplitude (hα : 1 < α) (hu : α < 2)
    (ha : 0 < a) (hl : a ≤ l) (hn : 0 < N) (he : δ * N = l)
    (hδ : 0 < δ) (hd : δ ≤ 1) (hT : 0 ≤ T) (m : ℕ) (hB : 0 ≤ B)
    (hi : ∀ t ∈ Icc 0 T, IntegrableOn (f t) (source δ))
    (hb : ∀ t ∈ Icc 0 T, ∀ᵐ q ∂volume.restrict (source δ), |f t q| ≤ B) :
    (∀ j, BddAbove (values T (modes α δ f) j)) ∧
    Summable (series m N l T (modes α δ f)) ∧
    (∑' j, series m N l T (modes α δ f) j) ≤ amplitudeCost α a m * δ^(-α-2) * B := by
  obtain ⟨h₁,h₂,h₃⟩ := modes_le hα hu ha hl hn he hδ hd hT m
    (B:=B * (π/2 * δ)) (by positivity) hi (fun t ht => size_of_amplitude hδ (hb t ht))
  refine ⟨h₁,h₂,h₃.trans_eq ?_⟩
  rw [operatorBound,amplitudeCost,price,rpow_sub hδ,rpow_two]
  field_simp
  ring

end GsqgSingular.PeriodicYoung

/- Jianuo Xu, 2026. CC BY 4.0. Based on the strip clock in
   x-jn/gsqg-blowup, Gsqg/TimeChange.lean,
   commit 5315524442723829cee65b04dccfa85617ac1f0a. -/
module

public import GsqgSingular.TimeChange

@[expose] public section

/-!
# The scalar stretching clock

The clock applies to a positive scalar stretch independently of how
the frame was constructed. The large-scale threshold precedes the
choice of the physical interval, the parent height, and all four paths.
-/

noncomputable section
namespace GsqgSingular.TimeChange

open Real Set Filter MeasureTheory GsqgSingular.StripTimes

variable {α c C C' lo hi τ l c₀ T P : ℝ} {χ b bstar : ℝ → ℝ}

/-- The upper constant may be enlarged without changing the time window
or the shear error. -/
theorem H2.raise {a : ℝ} (h : H2 a T c C P l χ b bstar) (hl : 0 < l) (hp : 0 < P)
    (hC : C ≤ C') : H2 a T c C' P l χ b bstar := by
  have hcp := mul_le_mul_of_nonneg_right hC hp.le
  refine ⟨fun t ht => ⟨(h.strain t ht).1, (h.strain t ht).2.trans
      (div_le_div_of_nonneg_right hcp (by positivity))⟩,
    fun t ht => ⟨(h.shear t ht).1, (h.shear t ht).2.trans hcp⟩, h.error, h.lip, ?_⟩
  filter_upwards [h.derivative] with t ht
  intro ht'
  obtain ⟨d,hd,hd'⟩ := ht ht'
  exact ⟨d,hd.trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right hC (sq_nonneg P)) (by positivity)),hd'⟩

/-- The clock lemma of Section 4 for any fixed A₁ ≥ 2010/α. No global
bound on log g is needed here. The terminal bound for the true shear has
constant 4 max(1,C). -/
theorem scalar_clock_at {A : ℝ} (ha : 0 < α) (ha' : α < 2) (hc : 0 < c) (C : ℝ)
    (hlo : 0 < lo) (hlh : lo ≤ hi) (hτ : 0 < τ) (hc₀ : 0 < c₀) (hA : exponent α ≤ A) :
    ∀ᶠ l : ℝ in atTop, ∀ f ∈ Icc lo hi, ∀ (T P : ℝ) (g χ b bstar : ℝ → ℝ),
      1 ≤ P → q l * P ≤ q l ^ 3 → T ≤ nextScale l ^ 40 → τ * l ^ 40 / P ≤ T →
      (∀ t ∈ Icc 0 T, 0 < g t) →
      (∀ t ∈ Icc 0 T, HasDerivWithinAt g (χ t * g t) (Icc 0 T) t) →
      (∀ u ∈ Icc 0 T, ∀ t ∈ Icc u T, g u ≤ l * g t) →
      H2 (T - τ * l ^ 40 / P) T c C P l χ b bstar →
      let v := speed α (q l * P) T g
      let S := FirstScale.duration c₀ f (nextScale l)
      ∃ a ∈ Ioo (T - τ * l ^ 40 / P) T,
        freq f T g a = q l ^ A ∧
        (∀ u ∈ Icc (T - τ * l ^ 40 / P) T, freq f T g u = q l ^ A → u = a) ∧
        T - a ≤ √(q l) / P ∧
        (∫ t in (0:ℝ)..a, v t) ≤ q l ^ (-1000:ℝ) ∧
        Late a T α (max 1 C) l (q l) S f g b bstar v A ∧
        (∀ s ∈ span a T v,
          let t := physical a T v s
          |bstar t / v t - b t / v t| ≤ 2 * q l ^ A * exp (-(l ^ (1/10:ℝ)))) := by
  let C' := max 1 C
  have hC : 1 ≤ C' := le_max_left _ _
  have hhi := hlo.trans_le hlh
  have hCp := zero_lt_one.trans_le hC
  let K := c₀ / lo + 8*C' + (8*hi*C'+4*C')
  have hk : 0 < K := by unfold K; positivity
  have h₁ : c₀ / lo ≤ K := by unfold K; nlinarith
  have h₂ : 8*C' ≤ K := by unfold K; nlinarith [div_pos hc₀ hlo]
  have h₃ : 8*hi*C'+4*C' ≤ K := by unfold K; linarith [div_pos hc₀ hlo]
  filter_upwards [eventual_requirements_at (C := C') (hi := hi) ha ha' hc hlo hτ hk hA] with l r
  intro f hf T P g χ b bstar hP hheight htime hwindow hg hd hgrowth h2
  have hL := zero_lt_one.trans_le r.L_ge
  have hK : 8*f*C'+4*C' ≤ K := by linarith only [h₃,mul_le_mul_of_nonneg_right hf.2 hCp.le]
  obtain ⟨hS,hS'⟩ := FirstScale.duration_bounds hL hc₀ hlo hf.1 hf.2
  have hub : FirstScale.duration c₀ f (nextScale l) ≤ K * nextScale l ^ 41 := by
    apply hS'.trans
    rw [mul_div_right_comm]
    exact mul_le_mul_of_nonneg_right h₁ (by positivity)
  have h2' := h2.raise (zero_lt_one.trans_le r.l_ge) (zero_lt_one.trans_le hP) (le_max_right 1 C)
  obtain ⟨a,ha₁,hjoin,hunique,_,hwidth,hsmall,hlate⟩ :=
    scalar_join_at r ha ha' hc hC hlo hf hτ h₂ hK (le_trans (by positivity) hS) hub hP
      hheight htime hwindow hg (fun t ht => (hd _ ht).continuousWithinAt) hd hgrowth h2'
  exact ⟨a,ha₁,hjoin,hunique,hwidth,hsmall,hlate,
    fun _ hs => hlate.sharp_error (h2'.restrict ha₁.1.le) hs⟩


/-- The uniform clock with the smallest allowed exponent. -/
theorem scalar_clock (ha : 0 < α) (ha' : α < 2) (hc : 0 < c) (C : ℝ)
    (hlo : 0 < lo) (hlh : lo ≤ hi) (hτ : 0 < τ) (hc₀ : 0 < c₀) :
    ∀ᶠ l : ℝ in atTop, ∀ f ∈ Icc lo hi, ∀ (T P : ℝ) (g χ b bstar : ℝ → ℝ),
      1 ≤ P → q l * P ≤ q l ^ 3 → T ≤ nextScale l ^ 40 → τ * l ^ 40 / P ≤ T →
      (∀ t ∈ Icc 0 T, 0 < g t) →
      (∀ t ∈ Icc 0 T, HasDerivWithinAt g (χ t * g t) (Icc 0 T) t) →
      (∀ u ∈ Icc 0 T, ∀ t ∈ Icc u T, g u ≤ l * g t) →
      H2 (T - τ * l ^ 40 / P) T c C P l χ b bstar →
      let v := speed α (q l * P) T g
      let S := FirstScale.duration c₀ f (nextScale l)
      ∃ a ∈ Ioo (T - τ * l ^ 40 / P) T,
        freq f T g a = q l ^ exponent α ∧
        (∀ u ∈ Icc (T - τ * l ^ 40 / P) T, freq f T g u = q l ^ exponent α → u = a) ∧
        T - a ≤ √(q l) / P ∧
        (∫ t in (0:ℝ)..a, v t) ≤ q l ^ (-1000:ℝ) ∧
        Late a T α (max 1 C) l (q l) S f g b bstar v ∧
        (∀ s ∈ span a T v,
          let t := physical a T v s
          |bstar t / v t - b t / v t| ≤ 2 * q l ^ exponent α * exp (-(l ^ (1/10:ℝ)))) :=
  scalar_clock_at ha ha' hc C hlo hlh hτ hc₀ le_rfl

end GsqgSingular.TimeChange

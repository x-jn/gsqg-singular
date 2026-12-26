/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.SmoothDomain
public import GsqgSingular.Endpoint
public import GsqgSingular.Prescribe

@[expose] public section

/-!
# From a compact family to a single true singularity

Only continuity of the input family at order four is needed.
An unbounded sequence may vary the datum inside this family, the time
and the length of the classical interval. The witness need not be a
datum at which a finite experiment was run.
-/

noncomputable section
open Filter Set
open scoped ENNReal Topology

namespace GsqgSingular.Outer
open SmoothStability

variable {α S T : ℝ} {f : Field} {X : Type*} {F : X → Field} {K : Set X}

/-- Large values are measured along actual orbits of the unforced equation. -/
def Large (α S : ℝ) (F : X → Field) (K : Set X) : Prop :=
  ∀ B : ℝ, ∃ x ∈ K, ∃ R ≤ S, ∃ θ u, Solves α (F x) R θ u ∧
    ∃ t ∈ Icc 0 R, B < (wiener α (θ t)).toReal

/-- The candidate need not be centred in the construction. -/
theorem extract (hα : 1 < α) (hu : α ≤ 2) (hS : 0 < S)
    (hf : ∀ x ∈ K, SmoothPeriodic (F x))
    (h : ¬∀ x ∈ K, ExistsThrough α (F x) S) :
    ∃ x ∈ K, ∃ T ≤ S, BlowupAt α T (center (F x)) := by
  obtain ⟨x, hx, hl⟩ := Lifetime.failing_datum F hS h
  exact ⟨x, hx, Lifetime.blowup_at_of_le (localTheory hα hu) (centered_datum (hf x hx))
    ((Shift.lifetime_centered α (F x)).trans_le hl)⟩

/-- Relative stability bounds the Wiener seminorm uniformly even for
nearby solutions stopped early. -/
theorem neighbourhood_bound (hα : 1 < α) (hu : α ≤ 2)
    (h : ExistsThrough α f S) :
    ∃ A B : ℝ, 1 ≤ A ∧ ∀ g, SmoothPeriodic g → sqDist 4 f g * A < 1 →
    ∀ R ≤ S, ∀ θ u, Solves α g R θ u →
      ∀ t ∈ Icc 0 R, (wiener α (θ t)).toReal ≤ B := by
  obtain ⟨ψ, v, hv⟩ := h
  obtain ⟨A, hA, ha⟩ := relative hα hu le_rfl hv
  obtain ⟨b, _, hb⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hv.positive.le)
    (hv.hs_continuous 4)
  refine ⟨A, Wiener.embedding * Real.sqrt (2 * (hsEnergy 4 (fourier (ψ b)) + 1)), hA, ?_⟩
  intro g _ hi R hR θ u hθ t ht
  have ht' := Icc_subset_Icc_right hR ht
  have htθ := Lifetime.slice hθ ht
  have htg := (ha hR hθ hi t ht).trans hi.le
  exact (Wiener.le_h4_of_smooth hα hu htθ).trans
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
      ((energy_le_add_dist 4 (Lifetime.slice hv ht') htθ).trans
        (mul_le_mul_of_nonneg_left (add_le_add (hb ht') htg) (by norm_num))))
      Wiener.embedding_pos.le)

/-- Even if the test data change at each stage, a subsequence converging
in H⁴ to a smooth datum suffices when the observed values diverge. -/
theorem converging {g : ℕ → Field} (hα : 1 < α) (hu : α ≤ 2) (hS : 0 < S)
    (hf : SmoothPeriodic f) (hg : ∀ n, SmoothPeriodic (g n))
    (hc : Tendsto (fun n => sqDist 4 f (g n)) atTop (𝓝 0))
    (hd : ∀ B : ℝ, ∃ᶠ n in atTop, ∃ R ≤ S, ∃ θ u, Solves α (g n) R θ u ∧
      ∃ t ∈ Icc 0 R, B < (wiener α (θ t)).toReal) :
    ∃ T ≤ S, BlowupAt α T (center f) := by
  suffices hn : ¬ExistsThrough α f S by
    exact Lifetime.blowup_at_of_le (localTheory hα hu) (centered_datum hf)
      ((Shift.lifetime_centered α f).trans_le (Lifetime.lifetime_le_of_not_closed hS hn))
  intro h
  obtain ⟨A, B, _, hb⟩ := neighbourhood_bound hα hu h
  have he := (hc.mul_const A).eventually (gt_mem_nhds (by simp : (0 : ℝ) * A < 1))
  obtain ⟨n, ⟨R, hR, θ, u, hs, t, ht, hm⟩, hn⟩ := ((hd B).and_eventually he).exists
  exact hm.not_ge (hb _ (hg n) hn R hR θ u hs t ht)

variable [TopologicalSpace X]

/-- Uniform bounds over an H⁴-continuous compact family with universal survival. -/
theorem compact_bound (hα : 1 < α) (hu : α ≤ 2)
    (hk : IsCompact K) (hf : ∀ x ∈ K, SmoothPeriodic (F x))
    (hc : ∀ x ∈ K, Tendsto (fun y => sqDist 4 (F x) (F y)) (𝓝[K] x) (𝓝 0))
    (hs : ∀ x ∈ K, ExistsThrough α (F x) S) :
    ∃ B : ℝ, ∀ x ∈ K, ∀ R ≤ S, ∀ θ u, Solves α (F x) R θ u →
      ∀ t ∈ Icc 0 R, (wiener α (θ t)).toReal ≤ B := by
  let P (s : Set X) := ∃ B : ℝ, ∀ x ∈ s, ∀ R ≤ S, ∀ θ u, Solves α (F x) R θ u →
      ∀ t ∈ Icc 0 R, (wiener α (θ t)).toReal ≤ B
  apply hk.induction_on (p := P)
  · exact ⟨0, fun _ hx => False.elim hx⟩
  · rintro s t hst ⟨B, hb⟩
    exact ⟨B, fun x hx => hb x (hst hx)⟩
  · rintro s t ⟨A, ha⟩ ⟨B, hb⟩
    refine ⟨max A B, ?_⟩
    rintro x (hx|hx) R hr θ u h r ht
    · exact (ha x hx R hr θ u h r ht).trans (le_max_left _ _)
    · exact (hb x hx R hr θ u h r ht).trans (le_max_right _ _)
  · intro x hx
    obtain ⟨A, B, _, hb⟩ := neighbourhood_bound hα hu (hs x hx)
    have he := ((hc x hx).mul_const A).eventually (gt_mem_nhds (by simp : (0 : ℝ) * A < 1))
    exact ⟨{y ∈ K | sqDist 4 (F x) (F y) * A < 1}, inter_mem self_mem_nhdsWithin he,
      B, fun y hy => hb _ (hf y hy.1) hy.2⟩

/-- The datum witnessing finite time belongs to the original candidate
family up to the mean. No particular trial point is singled out. -/
theorem compact_failure (hα : 1 < α) (hu : α ≤ 2) (hS : 0 < S)
    (hk : IsCompact K) (hf : ∀ x ∈ K, SmoothPeriodic (F x))
    (hc : ∀ x ∈ K, Tendsto (fun y => sqDist 4 (F x) (F y)) (𝓝[K] x) (𝓝 0))
    (hd : Large α S F K) :
    ∃ x ∈ K, ∃ T ≤ S, BlowupAt α T (center (F x)) := by
  apply extract hα hu hS hf
  intro hs
  obtain ⟨B, hb⟩ := compact_bound hα hu hk hf hc hs
  obtain ⟨x, hx, R, hr, θ, u, h, t, ht, hh⟩ := hd B
  exact hh.not_ge (hb x hx R hr θ u h t ht)

theorem compact_iff (hα : 1 < α) (hu : α ≤ 2) (hS : 0 < S)
    (hk : IsCompact K) (hf : ∀ x ∈ K, SmoothPeriodic (F x))
    (hc : ∀ x ∈ K, Tendsto (fun y => sqDist 4 (F x) (F y)) (𝓝[K] x) (𝓝 0)) :
    Large α S F K ↔ ∃ x ∈ K, ∃ T ≤ S, BlowupAt α T (center (F x)) := by
  refine ⟨compact_failure hα hu hS hk hf hc, ?_⟩
  rintro ⟨x, hx, T, hTS, _, hT, hl, _⟩ B
  have he := (Shift.lifetime_centered α (F x)).symm.trans hl
  obtain ⟨θ, u, hm, hd⟩ := localTheory hα hu _ (hf x hx)
  have hs (r : ℝ) (hr : 0 < r) (hrT : r < T) : Solves α (F x) r θ u :=
    hm.solves r hr (((ENNReal.ofReal_lt_ofReal_iff hT).mpr hrT).trans_eq he.symm)
  obtain ⟨t, ht, h⟩ := Wiener.arbitrarily_large hα hu hT
    (fun r hr hrt => let j := hs r hr hrt; ⟨hr, j.smooth, j.periodic⟩) (hd T he) hT B
  have hp : 0 < t := (le_max_left _ _).trans_lt ht.1
  exact ⟨x, hx, t, ht.2.le.trans hTS, θ, u, hs _ hp ht.2, t, right_mem_Icc.mpr hp.le, h⟩

end GsqgSingular.Outer

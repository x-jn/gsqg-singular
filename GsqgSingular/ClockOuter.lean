/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.Clock
public import GsqgSingular.Outer

@[expose] public section

/-!
# How to use the clock in a finite construction

A threshold can be chosen before a finite trial point is selected. A bound
at the right endpoint of each physical prefix then certifies survival for
that trial point. Separately, unbounded observations across a compact
family and varying clocks imply failure for one datum in the family.
-/

noncomputable section
open Set
open scoped ENNReal
namespace GsqgSingular.Clock
open SmoothStability

variable {α T : ℝ} {K : Set Smooth} {f : Smooth}

theorem choose_threshold (hk : IsCompact K) (M : ℝ) :
    ∃ B : ℝ, M < B ∧ ∀ f ∈ K, h4 f.val < B := by
  obtain ⟨N, hn⟩ := hk.bddAbove_image continuous_h4.continuousOn
  refine ⟨max M N + 1, (le_max_left _ _).trans_lt (lt_add_one _), fun f hf => ?_⟩
  exact ((hn (mem_image_of_mem _ hf)).trans (le_max_right M N)).trans_lt (lt_add_one _)

variable (hα : 1 < α) (hu : α ≤ 2)

/-- The premise is required only for this trial point and only at endpoints
where the path is already known to be physical, with identity clock and
strictly subthreshold earlier readings. -/
theorem bootstrap (B : ℝ) (hT : 0 < T) (hi : h4 f.val < B)
    (hstep : ∀ b ∈ Ioc 0 T, EqOn (sigma hα hu B f) id (Icc 0 b) →
      Solves α f.val b (transported hα hu B f) (physicalVelocity hα hu B f) →
      (∀ t ∈ Ico 0 b, h4 (transported hα hu B f t) < B) →
      h4 (transported hα hu B f b) < B) :
    (∀ t ∈ Icc 0 T, h4 (transported hα hu B f t) < B) ∧
      EqOn (sigma hα hu B f) id (Icc 0 T) ∧ T ∈ times α f ∧
      Solves α f.val T (transported hα hu B f) (physicalVelocity hα hu B f) := by
  have h (t : ℝ) (ht : t ∈ Icc 0 T) : h4 (transported hα hu B f t) < B := by
    by_contra! hg
    obtain ⟨b, hb, he, hlt, hid, _, hs⟩ := first_contact hα hu B hi ⟨t, ht, hg⟩
    exact (hstep b hb hid hs hlt).ne he
  exact ⟨h, true_prefix hα hu B hT (fun t ht => (h t ht).le)⟩

/-- If all data in a compact family survive, every continuous observable
of the scalar is bounded uniformly on all clocked histories. In particular,
the bound is independent of the threshold and of the reading. -/
theorem compact_bound (hk : IsCompact K) (hs : ∀ f ∈ K, ExistsThrough α f.val T)
    {Φ : Smooth → ℝ} (hc : Continuous Φ) :
    ∃ M : ℝ, ∀ f ∈ K, ∀ B : ℝ, ∀ t ∈ Icc 0 T, Φ (state hα hu B f t) ≤ M := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hk
  let D (f : K) : domain α T := ⟨f.val, hs f.val f.property⟩
  have hd : Continuous D := continuous_subtypeVal.subtype_mk fun f => hs f.val f.property
  let H (p : K × Icc (0:ℝ) T) := Φ (trajectory (D p.1) p.2)
  have hH : Continuous H := hc.comp ((continuous_trajectory hα hu T).comp
    ((hd.comp continuous_fst).prodMk continuous_snd))
  obtain ⟨M, hM⟩ := isCompact_univ.bddAbove_image hH.continuousOn
  refine ⟨M, fun f hf B t ht => ?_⟩
  let g : K := ⟨f, hf⟩
  have hst := (sigma_le hα hu B f ht.1).trans ht.2
  let s : Icc (0:ℝ) T := ⟨sigma hα hu B f t, (sigma_mem hα hu B f t).1, hst⟩
  have hv : state hα hu B f t = trajectory (D g) s := state_trajectory hα hu B (D g) hst
  rw [hv]
  exact hM (mem_image_of_mem H (mem_univ (g, s)))

/-- The witness need not be any of the tested trial points. The output
is a single smooth mean-zero datum for the original unforced equation. -/
theorem compact_failure (hT : 0 < T) (hk : IsCompact K) {Φ : Smooth → ℝ}
    (hc : Continuous Φ)
    (h : ∀ M : ℝ, ∃ f ∈ K, ∃ B : ℝ, ∃ t ∈ Icc 0 T, M < Φ (state hα hu B f t)) :
    ∃ f ∈ K, ∃ R ≤ T, BlowupAt α R (center f.val) := by
  refine Outer.extract (F := Smooth.val) hα hu hT (fun f _ => f.regular) fun hs => ?_
  obtain ⟨M, hM⟩ := compact_bound hα hu hk hs hc
  obtain ⟨f, hf, B, t, ht, hg⟩ := h M
  exact hg.not_ge (hM f hf B t ht)

/-- The varying-datum clock test is equivalent to genuine finite lifetime
somewhere in a compact family. No uniform lower bound on the physical
lengths of the test trajectories is needed. -/
theorem compact_iff (hT : 0 < T) (hk : IsCompact K) :
    (∀ M : ℝ, ∃ f ∈ K, ∃ B > M, ∃ t ∈ Ioc 0 T, h4 (transported hα hu B f t) = B) ↔
      ∃ f ∈ K, ∃ R ≤ T, BlowupAt α R (center f.val) := by
  constructor
  · intro h
    refine compact_failure hα hu hT hk continuous_h4 fun M => ?_
    obtain ⟨f, hf, B, hB, t, ht, he⟩ := h M
    exact ⟨f, hf, B, t, Ioc_subset_Icc_self ht, hB.trans_eq he.symm⟩
  · rintro ⟨f, hf, R, hr, _, _, hl, _⟩ M
    have hs : lifetime α f.val ≤ ENNReal.ofReal T :=
      ((Shift.lifetime_centered α f.val).symm.trans hl).trans_le (ENNReal.ofReal_le_ofReal hr)
    let B := max M (h4 f.val) + 1
    exact ⟨f, hf, B, (le_max_left _ _).trans_lt (lt_add_one _),
      (failure_iff hα hu f hT).mp hs B ((le_max_right _ _).trans_lt (lt_add_one _))⟩

end GsqgSingular.Clock

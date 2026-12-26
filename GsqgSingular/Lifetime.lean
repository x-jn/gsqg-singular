/- Adapted from Jianuo Xu, x-jn/gsqg-blowup, Gsqg/Lifetime.lean,
   commit 5315524442723829cee65b04dccfa85617ac1f0a. CC BY 4.0. -/
module

public import GsqgSingular.Spec
public import GsqgSingular.Gradient
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Closed-time solutions and the maximal interval

This is the time-domain part of `ou:local` (i) and the endpoint argument
in `ou:main`. All statements refer to the actual gSQG equation. Uniqueness
is always on intervals of existence. No conditions are imposed on the
extensions of the scalar and velocity outside those intervals.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped ContDiff ENNReal Topology
namespace GsqgSingular.Lifetime

variable {α s S T : ℝ} {f : Field} {θ ψ : Path} {u v : Velocity}

/-- Every time slice of a closed solution, including both endpoints, is
a legitimate smooth periodic datum for a restart. -/
theorem slice (h : Solves α f S θ u) (hs : s ∈ Icc 0 S) :
    SmoothPeriodic (θ s) := by
  refine ⟨?_, h.periodic s hs⟩
  exact h.smooth.comp_contDiff
    ((contDiff_const (c := s)).prodMk contDiff_id) (fun _ => ⟨hs, trivial⟩)

/-- Restriction preserves the one-sided transport equation at the new endpoint. -/
theorem restrict (h : Solves α f S θ u) (hs : 0 < s) (hsS : s ≤ S) :
    Solves α f s θ u := by
  have hi : Icc 0 s ⊆ Icc 0 S := Icc_subset_Icc_right hsS
  exact ⟨hs, h.initial,
    h.smooth.mono (prod_mono_left hi), h.velocitySmooth.mono (prod_mono_left hi),
    fun t ht => h.periodic t (hi ht), fun t ht => h.velocityPeriodic t (hi ht),
    fun t ht => h.law t (hi ht), fun t ht x => (h.transport t (hi ht) x).mono hi⟩

theorem congr (h : Solves α f S θ u) (hθ : EqOn ψ θ (Icc 0 S)) (hu : EqOn v u (Icc 0 S)) :
    Solves α f S ψ v where
  positive := h.positive
  initial := (hθ (left_mem_Icc.mpr h.positive.le)).trans h.initial
  smooth := h.smooth.congr fun p hp => congrFun (hθ hp.1) p.2
  velocitySmooth := h.velocitySmooth.congr fun p hp => congrFun (hu hp.1) p.2
  periodic t ht := by rw [hθ ht]; exact h.periodic t ht
  velocityPeriodic t ht := by rw [hu ht]; exact h.velocityPeriodic t ht
  law t ht := by rw [hθ ht, hu ht]; exact h.law t ht
  transport t ht x := by
    rw [hθ ht, hu ht]
    exact (h.transport t ht x).congr_of_mem (fun _ hr => congrFun (hθ hr) x) ht

theorem closed_positive (h : ExistsThrough α f S) : 0 < S := by
  obtain ⟨_, _, h⟩ := h
  exact h.positive

theorem closed_le_lifetime (h : ExistsThrough α f S) :
    ENNReal.ofReal S ≤ lifetime α f :=
  le_iSup₂ (f := fun R (_ : ExistsThrough α f R) => ENNReal.ofReal R) S h

/-- The supremum provides a *longer* interval whenever S is strictly below it.
This holds also for infinite lifetime and needs no continuation estimate. -/
theorem lt_lifetime_iff :
    ENNReal.ofReal S < lifetime α f ↔ ∃ T : ℝ, S < T ∧ ExistsThrough α f T := by
  constructor
  · intro h
    obtain ⟨T, ht⟩ := lt_iSup_iff.mp h
    obtain ⟨hT, hst⟩ := lt_iSup_iff.mp ht
    exact ⟨T, (ENNReal.ofReal_lt_ofReal_iff (closed_positive hT)).mp hst, hT⟩
  · rintro ⟨T, hst, hT⟩
    exact lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff (closed_positive hT)).mpr hst)
      (closed_le_lifetime hT)

theorem positive_iff :
    0 < lifetime α f ↔ ∃ T : ℝ, ExistsThrough α f T := by
  constructor
  · intro h
    obtain ⟨T, _, hT⟩ := (lt_lifetime_iff (S := 0)).mp (by simpa using h)
    exact ⟨T, hT⟩
  · rintro ⟨T, hT⟩
    exact lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (closed_positive hT)) (closed_le_lifetime hT)

theorem closed_of_lt_lifetime (hs : 0 < S) (hl : ENNReal.ofReal S < lifetime α f) :
    ExistsThrough α f S := by
  obtain ⟨T, hst, θ, u, h⟩ := lt_lifetime_iff.mp hl
  exact ⟨θ, u, restrict h hs hst.le⟩

theorem lifetime_le_of_not_closed (hs : 0 < S) (h : ¬ExistsThrough α f S) :
    lifetime α f ≤ ENNReal.ofReal S :=
  le_of_not_gt fun hlt => h (closed_of_lt_lifetime hs hlt)

/-- In particular the upper bound in §7 uses T itself, with no loss of time. -/
theorem not_closed_iff (h : Maximal α f θ u) (hs : 0 < S) :
    ¬ExistsThrough α f S ↔ lifetime α f ≤ ENNReal.ofReal S :=
  ⟨lifetime_le_of_not_closed hs, fun hl hc => (not_lt.mpr hl) (h.extendible S hc)⟩

theorem closed_iff (h : Maximal α f θ u) (hs : 0 < S) :
    ExistsThrough α f S ↔ ENNReal.ofReal S < lifetime α f :=
  ⟨h.extendible S, closed_of_lt_lifetime hs⟩

theorem lifetime_eq (h : Maximal α f θ u) (hT : 0 < T)
    (hl : ∀ s : ℝ, 0 < s → s < T → ExistsThrough α f s)
    (hc : ¬ExistsThrough α f T) : lifetime α f = ENNReal.ofReal T := by
  refine le_antisymm (lifetime_le_of_not_closed hT hc) (le_of_not_gt ?_)
  intro hlt
  have hn := (hlt.trans ENNReal.ofReal_lt_top).ne
  have ht := ENNReal.toReal_pos h.positive.ne' hn
  have he := ENNReal.ofReal_toReal hn
  have hs := hl _ ht ((ENNReal.ofReal_lt_ofReal_iff hT).mp (he.trans_lt hlt))
  exact (h.extendible _ hs).ne he

/-- Uniqueness is only required when the two closed endpoints are equal. -/
def UniqueClosed (α : ℝ) : Prop :=
  ∀ {f : Field} {S : ℝ} {θ ψ : Path} {u v : Velocity},
    Solves α f S θ u → Solves α f S ψ v →
    EqOn θ ψ (Icc 0 S) ∧ EqOn u v (Icc 0 S)

theorem agree (hu : UniqueClosed α) (h : Solves α f S θ u) (k : Solves α f T ψ v)
    (hs : s ∈ Icc 0 S) (ht : s ∈ Icc 0 T) : θ s = ψ s ∧ u s = v s := by
  have hp := lt_min h.positive k.positive
  have hmem : s ∈ Icc 0 (min S T) := ⟨hs.1, le_min hs.2 ht.2⟩
  have H := hu (restrict h hp (min_le_left ..)) (restrict k hp (min_le_right ..))
  exact ⟨H.1 hmem, H.2 hmem⟩

/-- The compatible family of *all* closed solutions glues by pointwise choice.
Smoothness follows by equality on each closed subinterval. -/
theorem glue (hu : UniqueClosed α) (f : Field) :
    ∃ θ u, ∀ S ψ v, Solves α f S ψ v →
      EqOn ψ θ (Icc 0 S) ∧ EqOn v u (Icc 0 S) := by
  classical
  let P := fun (t : ℝ) (w : Field × (Point → Point)) =>
    ∃ S ψ v, Solves α f S ψ v ∧ t ∈ Icc 0 S ∧ ψ t = w.1 ∧ v t = w.2
  let W := fun t => Classical.epsilon (P t)
  refine ⟨fun t => (W t).1, fun t => (W t).2, ?_⟩
  intro S ψ v h
  have H : ∀ t ∈ Icc 0 S, ψ t = (W t).1 ∧ v t = (W t).2 := by
    intro t ht
    have hw : P t (W t) := Classical.epsilon_spec ⟨(ψ t, v t), S, ψ, v, h, ht, rfl, rfl⟩
    obtain ⟨T, χ, w, k, ht', hχ, hw⟩ := hw
    have ha := agree hu h k ht ht'
    exact ⟨ha.1.trans hχ, ha.2.trans hw⟩
  exact ⟨fun _ ht => (H _ ht).1, fun _ ht => (H _ ht).2⟩

/-- Order-theoretic assembly after establishing strict extension analytically. -/
theorem maximal_of_extension (hu : UniqueClosed α) (h0 : ∃ S, ExistsThrough α f S)
    (he : ∀ S, ExistsThrough α f S → ∃ T, S < T ∧ ExistsThrough α f T) :
    ∃ θ u, Maximal α f θ u := by
  obtain ⟨θ, u, h⟩ := glue hu f
  refine ⟨θ, u, positive_iff.mpr h0, ?_, fun S hc => lt_lifetime_iff.mpr (he S hc), h⟩
  intro S hS hl
  obtain ⟨ψ, v, k⟩ := closed_of_lt_lifetime hS hl
  exact congr k (h S ψ v k).1.symm (h S ψ v k).2.symm

theorem maximal_unique (h : Maximal α f θ u) (k : Maximal α f ψ v)
    (hs : 0 ≤ s) (hl : ENNReal.ofReal s < lifetime α f) :
    θ s = ψ s ∧ u s = v s := by
  obtain ⟨T, hst, hT⟩ := lt_lifetime_iff.mp hl
  have hm : s ∈ Icc 0 T := ⟨hs, hst.le⟩
  have hk := k.unique T θ u (h.solves T (closed_positive hT) (h.extendible T hT))
  exact ⟨hk.1 hm, hk.2 hm⟩

/-- The equations without a choice of time origin. -/
private structure OnInterval (α : ℝ) (I : Set ℝ) (θ : Path) (u : Velocity) : Prop where
  smooth : ContDiffOn ℝ ∞ (Function.uncurry θ) (I ×ˢ (univ : Set Point))
  velocitySmooth : ContDiffOn ℝ ∞ (Function.uncurry u) (I ×ˢ (univ : Set Point))
  periodic : ∀ t ∈ I, Periodic (θ t)
  velocityPeriodic : ∀ t ∈ I, Periodic (u t)
  law : ∀ t ∈ I, VelocityLaw α (θ t) (u t)
  transport : ∀ t ∈ I, ∀ x,
    HasDerivWithinAt (fun r => θ r x) (-(fderiv ℝ (θ t) x (u t x))) I t

private theorem onInterval (h : Solves α f S θ u) : OnInterval α (Icc 0 S) θ u :=
  ⟨h.smooth, h.velocitySmooth, h.periodic, h.velocityPeriodic, h.law, h.transport⟩

private theorem OnInterval.congr {I : Set ℝ} (h : OnInterval α I θ u)
    (hθ : EqOn ψ θ I) (hu : EqOn v u I) : OnInterval α I ψ v where
  smooth := h.smooth.congr fun p hp => congrFun (hθ hp.1) p.2
  velocitySmooth := h.velocitySmooth.congr fun p hp => congrFun (hu hp.1) p.2
  periodic t ht := by rw [hθ ht]; exact h.periodic t ht
  velocityPeriodic t ht := by rw [hu ht]; exact h.velocityPeriodic t ht
  law t ht := by rw [hθ ht, hu ht]; exact h.law t ht
  transport t ht x := by
    rw [hθ ht, hu ht]
    exact (h.transport t ht x).congr_of_mem (fun _ hr => congrFun (hθ hr) x) ht

private theorem OnInterval.shift {I J : Set ℝ} (h : OnInterval α I θ u) (b : ℝ)
    (hm : MapsTo (fun t => t + b) J I) :
    OnInterval α J (fun t => θ (t + b)) (fun t => u (t + b)) := by
  let F : ℝ × Point → ℝ × Point := fun p => (p.1 + b, p.2)
  have hd : ContDiff ℝ ∞ F := (contDiff_fst.add contDiff_const).prodMk contDiff_snd
  have hF : MapsTo F (J ×ˢ (univ : Set Point)) (I ×ˢ (univ : Set Point)) :=
    fun _ hp => ⟨hm hp.1, hp.2⟩
  refine ⟨h.smooth.comp hd.contDiffOn hF, h.velocitySmooth.comp hd.contDiffOn hF,
    fun _ ht => h.periodic _ (hm ht), fun _ ht => h.velocityPeriodic _ (hm ht),
    fun _ ht => h.law _ (hm ht), ?_⟩
  intro t ht x
  have ht' := h.transport _ (hm ht) x
  have hr : HasDerivWithinAt (fun r => r + b) 1 J t :=
    ((hasDerivAt_id' t).add_const b).hasDerivWithinAt
  exact (ht'.comp t hr hm).congr_deriv (mul_one _)

private theorem OnInterval.solves (h : OnInterval α (Icc 0 S) θ u)
    (hp : 0 < S) (h0 : θ 0 = f) : Solves α f S θ u :=
  ⟨hp, h0, h.smooth, h.velocitySmooth, h.periodic, h.velocityPeriodic, h.law, h.transport⟩

/-- Rebase the equation at any earlier time s. -/
theorem restart (h : Solves α f S θ u) (hs : 0 ≤ s) (hlt : s < S) :
    Solves α (θ s) (S - s) (fun t => θ (t + s)) (fun t => u (t + s)) := by
  have hm : MapsTo (fun t => t + s) (Icc 0 (S - s)) (Icc 0 S) :=
    fun _ ht => ⟨add_nonneg ht.1 hs, add_le_of_le_sub_right ht.2⟩
  exact ((onInterval h).shift s hm).solves (sub_pos.mpr hlt) (by simp)

/-- The smooth and transport conditions are local in the relative topology.
The strict overlap used below avoids a separate matching-of-jets argument. -/
private theorem OnInterval.localize {I : Set ℝ}
    (hloc : ∀ t ∈ I, ∃ J : Set ℝ, t ∈ J ∧ J ∈ 𝓝[I] t ∧ OnInterval α J θ u) :
    OnInterval α I θ u := by
  have hprod : ∀ p ∈ I ×ˢ (univ : Set Point), ∃ J : Set ℝ,
      p ∈ J ×ˢ (univ : Set Point) ∧
      J ×ˢ (univ : Set Point) ∈ 𝓝[I ×ˢ (univ : Set Point)] p ∧ OnInterval α J θ u := by
    intro p hp
    obtain ⟨J, hJ, hN, h⟩ := hloc _ hp.1
    obtain ⟨U, hU, hUI⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hN
    refine ⟨J, ⟨hJ, trivial⟩, ?_, h⟩
    exact mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
      ⟨Prod.fst ⁻¹' U, continuous_fst.continuousAt.preimage_mem_nhds hU,
        fun _ hq => ⟨hUI ⟨hq.1, hq.2.1⟩, trivial⟩⟩
  constructor
  · intro p hp
    obtain ⟨J, hJ, hN, h⟩ := hprod p hp
    exact (h.smooth p hJ).mono_of_mem_nhdsWithin hN
  · intro p hp
    obtain ⟨J, hJ, hN, h⟩ := hprod p hp
    exact (h.velocitySmooth p hJ).mono_of_mem_nhdsWithin hN
  · intro t ht
    obtain ⟨J, hJ, _, h⟩ := hloc t ht
    exact h.periodic t hJ
  · intro t ht
    obtain ⟨J, hJ, _, h⟩ := hloc t ht
    exact h.velocityPeriodic t hJ
  · intro t ht
    obtain ⟨J, hJ, _, h⟩ := hloc t ht
    exact h.law t hJ
  · intro t ht x
    obtain ⟨J, hJ, hN, h⟩ := hloc t ht
    exact (h.transport t hJ x).mono_of_mem_nhdsWithin hN

/-- Restart a little *before* the right endpoint. Equal initial data and
uniqueness on the overlap give a genuine smooth prolongation. -/
theorem extend_from_interior (hu : UniqueClosed α) (h : Solves α f S θ u)
    (hs : 0 ≤ s) (hlt : s < S) (hT : S - s < T) (he : ExistsThrough α (θ s) T) :
    ExistsThrough α f (s + T) := by
  obtain ⟨ψ, v, k⟩ := he
  have ha := hu (restart h hs hlt) (restrict k (sub_pos.mpr hlt) hT.le)
  let Θ : Path := fun t => if t ≤ S then θ t else ψ (t + -s)
  let V : Velocity := fun t => if t ≤ S then u t else v (t + -s)
  have hl : OnInterval α (Icc 0 S) Θ V := by
    apply (onInterval h).congr
    · exact fun _ ht => ite_eq_left ht.2
    · exact fun _ ht => ite_eq_left ht.2
  have hm : MapsTo (fun t => t + -s) (Icc s (s + T)) (Icc 0 T) := by
    intro t ht
    change 0 ≤ t + -s ∧ t + -s ≤ T
    constructor <;> linarith [ht.1, ht.2]
  have hr : OnInterval α (Icc s (s + T)) Θ V := by
    apply ((onInterval k).shift (-s) hm).congr
    · intro t ht
      by_cases htS : t ≤ S
      · have hj : t + -s ∈ Icc 0 (S - s) := ⟨(hm ht).1, by linarith⟩
        simp only [Θ, ite_eq_left htS]
        simpa using ha.1 hj
      · exact ite_eq_right htS
    · intro t ht
      by_cases htS : t ≤ S
      · have hj : t + -s ∈ Icc 0 (S - s) := ⟨(hm ht).1, by linarith⟩
        simp only [V, ite_eq_left htS]
        simpa using ha.2 hj
      · exact ite_eq_right htS
  have hfull : OnInterval α (Icc 0 (s + T)) Θ V := by
    apply OnInterval.localize
    intro t ht
    rcases lt_or_ge t S with htS | htS
    · refine ⟨Icc 0 S, ⟨ht.1, htS.le⟩, ?_, hl⟩
      exact mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
        ⟨Iio S, Iio_mem_nhds htS, fun _ hq => ⟨hq.2.1, le_of_lt hq.1⟩⟩
    · have hst := hlt.trans_le htS
      refine ⟨Icc s (s + T), ⟨hst.le, ht.2⟩, ?_, hr⟩
      exact mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
        ⟨Ioi s, Ioi_mem_nhds hst, fun _ hq => ⟨le_of_lt hq.1, hq.2.2⟩⟩
  exact ⟨Θ, V, hfull.solves (by linarith [h.positive])
    (by simp [Θ, h.positive.le, h.initial])⟩

/-- A short-time theorem with a uniform lifespan on bounded sublevels of A.
No horizon for a maximal solution is assumed here. For example, A can be
the squared Sobolev norm. -/
def UniformDuration (α : ℝ) (A : Field → ℝ) : Prop :=
  ∀ K : ℝ, ∃ δ : ℝ, 0 < δ ∧
    ∀ g : Field, SmoothPeriodic g → A g ≤ K → ExistsThrough α g δ

/-- A priori control only at regular endpoints of already existing solutions.
The bound may depend on the initial field and integral budget. -/
def IntegralControl (α : ℝ) (A : Field → ℝ) : Prop :=
  ∀ f : Field, ∀ B : ℝ≥0∞, B ≠ ⊤ → ∃ K : ℝ,
    ∀ {S : ℝ} {θ : Path} {u : Velocity}, Solves α f S θ u →
      (∫⁻ t in Ico 0 S, wiener α (θ t)) ≤ B → A (θ S) ≤ K

variable {A : Field → ℝ}

theorem initial_existence (h0 : UniformDuration α A) (hf : SmoothPeriodic f) :
    ∃ S : ℝ, ExistsThrough α f S := by
  obtain ⟨S, _, hS⟩ := h0 (A f)
  exact ⟨S, hS f hf le_rfl⟩

/-- The continuation argument in Lemma 6.3(i). No smoothness is assumed at T.
Use two intermediate times s < S so the fresh solution has a strict overlap
with the given one, even though there is no trace prescribed at T. -/
theorem continue_beyond (hu : UniqueClosed α) (h0 : UniformDuration α A)
    (hc : IntegralControl α A) (hT : 0 < T)
    (h : ∀ S : ℝ, 0 < S → S < T → Solves α f S θ u)
    (hB : ¬Diverges α θ T) :
    ∃ R : ℝ, T < R ∧ ExistsThrough α f R := by
  let B := ∫⁻ t in Ico 0 T, wiener α (θ t)
  obtain ⟨K, hk⟩ := hc f B hB
  obtain ⟨δ, hδ, hd⟩ := h0 K
  obtain ⟨s, hms, hsT⟩ := exists_between (max_lt hT (sub_lt_self T hδ))
  obtain ⟨S, hsS, hST⟩ := exists_between hsT
  have hs := (max_lt_iff.mp hms).1
  have hsδ := (max_lt_iff.mp hms).2
  have h1 := h s hs hsT
  have h2 := h S (hs.trans hsS) hST
  have hk' : A (θ s) ≤ K := hk h1 (lintegral_mono_set (Ico_subset_Ico_right hsT.le))
  have he := hd (θ s) (slice h1 (right_mem_Icc.mpr hs.le)) hk'
  exact ⟨s + δ, by linarith, extend_from_interior hu h2 hs.le hsS (by linarith) he⟩

theorem maximal_divergence (hu : UniqueClosed α) (h0 : UniformDuration α A)
    (hc : IntegralControl α A) (h : Maximal α f θ u)
    (he : lifetime α f = ENNReal.ofReal T) : Diverges α θ T := by
  have hT := ENNReal.ofReal_pos.mp (he ▸ h.positive : 0 < ENNReal.ofReal T)
  by_contra hB
  have hl : ENNReal.ofReal T < lifetime α f := by
    refine lt_lifetime_iff.mpr (continue_beyond (u := u) hu h0 hc hT ?_ hB)
    intro S hS hST
    exact h.solves S hS (((ENNReal.ofReal_lt_ofReal_iff hT).mpr hST).trans_eq he.symm)
  exact hl.ne he.symm

/-- An upper bound for the supremum and the local theory suffice to extract
the real horizon and its divergence statement for the *given* datum. -/
theorem blowup_at_of_le (h : LocalTheory α) (hf : Datum f)
    (hT : lifetime α f ≤ ENNReal.ofReal T) :
    ∃ t : ℝ, t ≤ T ∧ BlowupAt α t f := by
  obtain ⟨θ, u, hm, hd⟩ := h f hf.regular
  have hn : lifetime α f ≠ ⊤ := (hT.trans_lt ENNReal.ofReal_lt_top).ne
  have ht := ENNReal.toReal_pos hm.positive.ne' hn
  have he := ENNReal.ofReal_toReal hn
  have hp := ENNReal.ofReal_pos.mp (hm.positive.trans_le hT)
  exact ⟨_, (ENNReal.ofReal_le_ofReal_iff hp.le).mp (he.trans_le hT),
    hf, ht, he.symm, θ, u, hm, hd _ he.symm⟩

/-- The witness comes from negating universal survival, independently of any
fixed point constructed inside a proof by contradiction. -/
theorem failing_datum {X : Type*} {admissible : Set X} (F : X → Field) (hT : 0 < T)
    (h : ¬∀ x ∈ admissible, ExistsThrough α (F x) T) :
    ∃ x ∈ admissible, lifetime α (F x) ≤ ENNReal.ofReal T := by
  by_contra! H
  exact h fun x hx => closed_of_lt_lifetime hT (H x hx)

/-- Scalar energy estimate used both for the physical energy and for
differences. Derivatives are required only in the interior. -/
theorem gronwall {E g : ℝ → ℝ} (hS : 0 ≤ S)
    (hE : ContinuousOn E (Icc 0 S)) (hg : ContinuousOn g (Icc 0 S))
    (hd : ∀ t ∈ Ioo 0 S, ∃ d, HasDerivAt E d t ∧ d ≤ g t * E t) :
    E S ≤ E 0 * Real.exp (∫ t in (0 : ℝ)..S, g t) := by
  let G : ℝ → ℝ := fun s => ∫ t in (0 : ℝ)..s, g t
  have hc : ContinuousOn G (Icc 0 S) := by
    have hi : IntegrableOn g (uIcc 0 S) := by
      rw [uIcc_of_le hS]
      exact hg.integrableOn_Icc
    simpa only [G, uIcc_of_le hS] using intervalIntegral.continuousOn_primitive_interval hi
  have hG (t : ℝ) (ht : t ∈ Ioo 0 S) : HasDerivAt G (g t) t := by
    have h' := hg.mono (Ioo_subset_Icc_self (a := 0) (b := S))
    refine intervalIntegral.integral_hasDerivAt_right ?_
      (h'.stronglyMeasurableAtFilter isOpen_Ioo t ht) (hg.continuousAt (Icc_mem_nhds ht.1 ht.2))
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le ht.1.le]
    exact hg.mono (Icc_subset_Icc_right ht.2.le)
  let F := fun t => E t * Real.exp (-G t)
  have hF (t : ℝ) (ht : t ∈ interior (Icc 0 S)) :
      ∃ d, HasDerivAt F d t ∧ d ≤ 0 := by
    rw [interior_Icc] at ht
    obtain ⟨d, hd', hb⟩ := hd t ht
    refine ⟨_, hd'.mul (hG t ht).neg.exp, ?_⟩
    simp only [Pi.neg_apply]
    linarith [mul_le_mul_of_nonneg_right hb (Real.exp_pos (-G t)).le]
  have hincr : AntitoneOn F (Icc 0 S) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc ..) (hE.mul (Real.continuous_exp.comp_continuousOn hc.neg))
    · intro t ht
      obtain ⟨d, h, _⟩ := hF t ht
      exact h.differentiableAt.differentiableWithinAt
    · intro t ht
      obtain ⟨d, h, hn⟩ := hF t ht
      exact h.deriv.trans_le hn
  have hb := hincr (left_mem_Icc.mpr hS) (right_mem_Icc.mpr hS) hS
  have h0 : G 0 = 0 := by simp [G]
  change E S ≤ E 0 * Real.exp (G S)
  rw [← div_le_iff₀ (Real.exp_pos _), div_eq_mul_inv, ← Real.exp_neg]
  simpa only [F, h0, neg_zero, Real.exp_zero, mul_one] using hb

end GsqgSingular.Lifetime

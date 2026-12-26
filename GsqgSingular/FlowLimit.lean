/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.FlowTrials

@[expose] public section

/-!
# Recovering a specified singular datum from convergent smooth trials

A prescribed sequence of thresholds may grow as slowly or as fast as
desired. The corresponding approximants may have to be selected along a
subsequence. No assertion is made for the original diagonal.
-/

noncomputable section
open Set Filter
open scoped Topology

namespace GsqgSingular.Clock
open SmoothStability TorusFlow

variable {α T : ℝ} {f : Smooth} {g : ℕ → Smooth}

/-- Large observations frequently along a sequence suffice to identify the
limit datum, even if some of the early trials already fail before T. -/
theorem converging_flow_failure (hα : 1 < α) (hu : α ≤ 2) (hT : 0 < T)
    (hc : Tendsto g atTop (𝓝 f)) {Φ : Smooth × Smooth → ℝ} (hΦ : Continuous Φ)
    (hd : ∀ M : ℝ, ∃ᶠ n in atTop, ∃ B : ℝ, ∃ a b : Icc 0 T,
      M < Φ (displacementHistory hα hu B hT (g n) (a,b))) :
    ∃ R ≤ T, BlowupAt α R (center f.val) := by
  suffices h : ¬ExistsThrough α f.val T by
    exact Lifetime.blowup_at_of_le (localTheory hα hu) (centered_datum f.regular)
      ((Shift.lifetime_centered α f.val).trans_le (Lifetime.lifetime_le_of_not_closed hT h))
  intro h
  have he : ∀ᶠ n in atTop, g n ∈ domain α T := hc ((domain_isOpen hα hu T).mem_nhds h)
  obtain ⟨N,hN⟩ := eventually_atTop.1 he
  let G (n : ℕ) := g (n+N)
  have hk : IsCompact (insert f (range G)) := (hc.comp (tendsto_add_atTop_nat N)).isCompact_insert_range
  have hs : ∀ y ∈ insert f (range G), ExistsThrough α y.val T := by
    rintro _ (rfl|⟨n,rfl⟩)
    · exact h
    · exact hN (n+N) (Nat.le_add_left _ _)
  obtain ⟨M,hM⟩ := compact_flow_bound hα hu hT hk hs hΦ
  obtain ⟨n,⟨B,a,b,hg⟩,hn⟩ := ((hd M).and_eventually (eventually_ge_atTop N)).exists
  have hm : g n ∈ insert f (range G) := Or.inr ⟨n-N, by rw [show G (n-N) = g (n-N+N) from rfl,
    Nat.sub_add_cancel hn]⟩
  exact hg.not_ge (hM _ hm B a b)

/-- A diverging sequence of observations, with arbitrary thresholds. -/
theorem converging_third_failure (hα : 1 < α) (hu : α ≤ 2) (hT : 0 < T)
    (hc : Tendsto g atTop (𝓝 f)) {B : ℕ → ℝ}
    (hd : Tendsto (fun n => thirdNorm (terminalBack hα hu hT (B n) (g n))) atTop atTop) :
    ∃ R ≤ T, BlowupAt α R (center f.val) := by
  refine converging_flow_failure hα hu hT hc continuous_thirdNorm fun M => ?_
  exact ((hd.eventually (eventually_gt_atTop M)).mono fun n hn =>
    ⟨B n, ⟨T,right_mem_Icc.mpr hT.le⟩, ⟨0,left_mem_Icc.mpr hT.le⟩, hn⟩).frequently

/-- Prescribe both the approximation and an unbounded threshold sequence.
A subsequence of the approximation characterizes the failure of the limit. -/
theorem third_diagonal_iff (hα : 1 < α) (hu : α < 2) (hT : 0 < T)
    (hc : Tendsto g atTop (𝓝 f)) {B : ℕ → ℝ} (hB : Tendsto B atTop atTop) :
    (∃ R ≤ T, BlowupAt α R (center f.val)) ↔
      ∃ φ : ℕ → ℕ, StrictMono φ ∧
        Tendsto (fun n => thirdNorm (terminalBack hα hu.le hT (B n) (g (φ n)))) atTop atTop := by
  constructor
  · rintro ⟨R,hr,_,_,hl,_⟩
    let H (n : ℕ) (u : Smooth) := thirdNorm (terminalBack hα hu.le hT (B n) u)
    have hh := (Shift.lifetime_centered α f.val).symm.trans hl
    have hf : Tendsto (fun n => H n f) atTop atTop :=
      (terminal_third_tendsto hα hT hu hh hr).comp hB
    have hs (n : ℕ) : ∃ N : ℕ, ∀ m ≥ N, H n f - 1 < H n (g m) := by
      have hn : Continuous (H n) :=
        continuous_thirdNorm.comp (terminalBack hα hu.le hT (B n)).continuous
      exact eventually_atTop.mp ((hn.continuousAt.tendsto.comp hc).eventually
        (lt_mem_nhds (sub_lt_self _ one_pos)))
    choose N hN using hs
    let φ : ℕ → ℕ := Nat.rec (N 0) (fun n m => max (N (n+1)) (m+1))
    have hφ : StrictMono φ := strictMono_nat_of_lt_succ (fun n =>
      (Nat.lt_succ_self (φ n)).trans_le (le_max_right (N (n+1)) (φ n + 1)))
    have hn (n : ℕ) : N n ≤ φ n := by
      cases n with
      | zero => exact le_rfl
      | succ k => exact le_max_left (N (k+1)) (φ k + 1)
    refine ⟨φ,hφ,tendsto_atTop.2 fun M => ?_⟩
    filter_upwards [hf.eventually (eventually_ge_atTop (M+1))] with n hn'
    exact (le_sub_iff_add_le.mpr hn').trans (hN n _ (hn n)).le
  · rintro ⟨φ,hφ,hd⟩
    exact converging_third_failure hα hu.le hT (hc.comp hφ.tendsto_atTop) (B := B) hd

/-- Once the threshold exceeds a common bound, every two-time map agrees
with the true flow for every datum in a compact surviving family. -/
theorem eventually_physical_flow (hα : 1 < α) (hu : α ≤ 2) (hT : 0 < T)
    {K : Set Smooth} (hk : IsCompact K) (hs : ∀ f ∈ K, ExistsThrough α f.val T) :
    ∀ᶠ B in (atTop : Filter ℝ), ∀ f : K, displacementHistory hα hu B hT f.val =
      activeFlow hα hu T ⟨f.val,hs f.val f.property⟩ := by
  obtain ⟨C,hC⟩ := Clock.compact_bound hα hu hk hs continuous_h4
  filter_upwards [eventually_ge_atTop C] with B hB
  intro f
  let g : domain α T := ⟨f.val,hs f.val f.property⟩
  have he := (true_prefix hα hu B (f := f.val) hT (fun t ht =>
    (hC f.val f.property B t ht).trans hB)).1
  have ht (a : Icc 0 T) : physicalTime hα hu B (sigma_le hα hu B g.val hT.le) a = a :=
    Subtype.ext (he a.property)
  apply ContinuousMap.ext
  rintro ⟨a,b⟩
  exact (displacementHistory_physical hα hu hT B g a b).trans
    (congrArg (fun q => activeFlow hα hu T g q) (Prod.ext (ht a) (ht b)))

/-- For a given datum the whole flow history eventually stabilizes or
its terminal inverse third derivatives escape every finite bound. -/
theorem flow_dichotomy (hα : 1 < α) (hu : α < 2) (hT : 0 < T) (f : Smooth) :
    (ExistsThrough α f.val T ∧ ∃ F : C(Times T, Smooth × Smooth),
      ∀ᶠ B in atTop, displacementHistory hα hu.le B hT f = F) ∨
    (∃ R ≤ T, BlowupAt α R (center f.val) ∧
      Tendsto (fun B => thirdNorm (terminalBack hα hu.le hT B f)) atTop atTop) := by
  by_cases hs : ExistsThrough α f.val T
  · have hK : ∀ g ∈ ({f} : Set Smooth), ExistsThrough α g.val T := by
      rintro g hg
      rwa [mem_singleton_iff.mp hg]
    refine Or.inl ⟨hs,activeFlow hα hu.le T ⟨f,hs⟩,?_⟩
    exact (eventually_physical_flow hα hu.le hT isCompact_singleton hK).mono
      (fun B hB => hB ⟨f,mem_singleton f⟩)
  · have hl := (Shift.lifetime_centered α f.val).trans_le
      (Lifetime.lifetime_le_of_not_closed hT hs)
    obtain ⟨R,hr,h⟩ := Lifetime.blowup_at_of_le (localTheory hα hu.le)
      (centered_datum f.regular) hl
    exact Or.inr ⟨R,hr,h,terminal_third_tendsto hα hT hu
      ((Shift.lifetime_centered α f.val).symm.trans h.2.2.1) hr⟩

end GsqgSingular.Clock

namespace GsqgSingular.Schauder
open SmoothStability TorusFlow

/-- A statement for the specified limit, without compactness or bounds on
the family away from that limit. The clock thresholds are prescribed. -/
theorem finite_diagonal_iff {ι : Type*} {W : ι → Window} {lo hi : ι → ℝ}
    {α T : ℝ} (hα : 1 < α) (hu : α < 2) (hT : 0 < T)
    {f : Smooth} (hf : f ∈ family W lo hi) {B : ℕ → ℝ} (hB : Tendsto B atTop atTop) :
    (∃ R ≤ T, BlowupAt α R (center f.val)) ↔
      ∃ s : ℕ → Finset ι, ∃ z : ℕ → Trials W lo hi,
        Tendsto (fun n => assembled (s n) (z n)) atTop (𝓝 f) ∧
        Tendsto (fun n => thirdNorm (Clock.terminalBack hα hu.le hT (B n)
          (assembled (s n) (z n)))) atTop atTop := by
  constructor
  · intro h
    let : TopologicalSpace.PseudoMetrizableSpace Smooth :=
      observe_embedding.toIsInducing.pseudoMetrizableSpace
    obtain ⟨g,hg,hc⟩ := mem_closure_iff_seq_limit.mp hf
    obtain ⟨φ,hφ,hd⟩ := (Clock.third_diagonal_iff hα hu hT hc hB).mp h
    have hp (n : ℕ) : ∃ p : Finset ι × Trials W lo hi, assembled p.1 p.2 = g (φ n) := hg (φ n)
    choose p he using hp
    refine ⟨fun n => (p n).1, fun n => (p n).2, ?_, ?_⟩
    · exact (hc.comp hφ.tendsto_atTop).congr (fun n => (he n).symm)
    · simp_rw [he]
      exact hd
  · rintro ⟨s,z,hc,hd⟩
    exact Clock.converging_third_failure hα hu.le hT hc (B := B) hd

end GsqgSingular.Schauder

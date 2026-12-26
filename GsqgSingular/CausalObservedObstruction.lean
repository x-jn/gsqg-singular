/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.CausalObservedActiveShear
public import GsqgSingular.CausalObservedClock
public import GsqgSingular.TrialClosure
public import GsqgSingular.SchauderReduction

@[expose] public section

/-!
# A terminal observation criterion without a prefix bootstrap

Only the last matrix at the last time is tested. The test is required
only if the chosen trial stays physical through the horizon. In
particular, the criterion does not assert that these trials survive
and obtains a lifetime *at most* the prescribed horizon. It also
admits an error of up to half the final lower bound.
-/

noncomputable section
open Set Filter
open scoped Topology
namespace GsqgSingular.Causal.Observed.Obstruction

open SmoothStability Scales LayerScale FrameChain FiniteHistory TrialUpdate

variable {α b first c C τ c₀ : ℝ} {d : WaveBounds} {K : ℕ → ℝ}
  {W : ℕ → Schauder.Window} {lo hi : ℕ → ℝ}

theorem compact_survivors (ha : 1 < α) (hu : α < 2)
    {S : Set Smooth} (hk : IsCompact S) (hs : ∀ f ∈ S, ExistsThrough α f.val (T b)) :
    ∃ A G : ℝ, ∀ n (x : Schauder.Trials W lo hi), datum n x ∈ S →
      ∀ B ≥ A, FiniteHistory.physical ha hu n B x (T b) ∧
        ‖matrix ha hu.le B (T_pos b) n x n (T b)‖ ≤ G := by
  obtain ⟨A,hA⟩ := Clock.compact_bound ha hu.le hk hs Clock.continuous_h4
  let : CompactSpace S := isCompact_iff_compactSpace.mp hk
  let D : S → domain α (T b) := fun f => ⟨f.val,hs _ f.property⟩
  have hD : Continuous D := continuous_subtypeVal.subtype_mk fun f => hs _ f.property
  let t : Icc 0 (T b) := ⟨T b,right_mem_Icc.mpr (T_pos b).le⟩
  let Φ := fun f => ‖fderiv ℝ (SmoothStability.velocity (D f) t) 0‖
  have hG : Continuous Φ := ((Shear.gradient_continuous ha hu.le t).comp hD).norm
  obtain ⟨G,hg⟩ := isCompact_univ.bddAbove_image hG.continuousOn
  refine ⟨A,G,?_⟩
  intro n x hx B hB
  obtain ⟨he,_,hp⟩ := Clock.true_prefix ha hu.le B (f := datum n x) (T_pos b)
    (fun r hr => (hA _ hx B r hr).trans hB)
  let f : S := ⟨datum n x,hx⟩
  have hv := (Stability.unique_closed ha hu.le hp (solves (D f))).2 t.property
  refine ⟨⟨he,hp⟩,?_⟩
  rw [matrix_speed ha hu.le B (T_pos b) n x n (right_mem_Icc.mpr (T_pos b).le),
    ← total ha hu.le B (T_pos b) n x (right_mem_Icc.mpr (T_pos b).le)]
  change ‖fderiv ℝ (Clock.physicalVelocity ha hu.le B (datum n x) t) 0‖ ≤ G
  rw [hv]
  exact hg (mem_image_of_mem Φ (mem_univ f))

/-- Every smooth accumulation point of a sequence that passes the
conditional terminal test is a failing datum, up to centering. -/
theorem converging (ha : 1 < α) (hu : α < 2) {N : ℕ → ℕ} {B L : ℕ → ℝ}
    {x : ℕ → Schauder.Trials W lo hi} {f : Smooth}
    (hB : Tendsto B atTop atTop) (hL : Tendsto L atTop atTop)
    (hc : Tendsto (fun n => datum (N n) (x n)) atTop (𝓝 f))
    (h : ∀ n, FiniteHistory.physical ha hu (N n) (B n) (x n) (T b) →
      L n ≤ ‖matrix ha hu.le (B n) (T_pos b) (N n) (x n) (N n) (T b)‖) :
    ∃ R ≤ T b, BlowupAt α R (center f.val) := by
  suffices h : ¬ExistsThrough α f.val (T b) by
    exact Lifetime.blowup_at_of_le (localTheory ha hu.le) (centered_datum f.regular)
      ((Shift.lifetime_centered α f.val).trans_le (Lifetime.lifetime_le_of_not_closed (T_pos b) h))
  intro hs
  let g := fun n => datum (N n) (x n)
  have he : ∀ᶠ n in atTop, g n ∈ domain α (T b) :=
    hc ((domain_isOpen ha hu.le (T b)).mem_nhds hs)
  obtain ⟨k,hk⟩ := eventually_atTop.mp he
  let S := insert f (range fun n => g (n+k))
  have hS : IsCompact S := (hc.comp (tendsto_add_atTop_nat k)).isCompact_insert_range
  have huS : ∀ u ∈ S, ExistsThrough α u.val (T b) := by
    rintro _ (rfl|⟨n,rfl⟩)
    · exact hs
    · exact hk _ (Nat.le_add_left _ _)
  obtain ⟨A,G,hG⟩ := compact_survivors (W := W) (lo := lo) (hi := hi) ha hu hS huS
  obtain ⟨n,h₁,h₂,h₃⟩ := ((hB.eventually (eventually_ge_atTop A)).and
    ((hL.eventually (eventually_gt_atTop G)).and (eventually_ge_atTop k))).exists
  have hn : g n ∈ S := Or.inr ⟨n-k, by change g (n-k+k) = _; rw [Nat.sub_add_cancel h₃]⟩
  obtain ⟨hp,hg⟩ := hG (N n) (x n) hn _ h₁
  exact h₂.not_ge ((h n hp).trans hg)

theorem summable_caps (ha : 1 < α) (hb : 0 < b) (hc : 0 < c) (v : List Bool) :
    Summable fun i => LayerScale.upper α b first c i * (box b first K i).cap v := by
  rw [← summable_nat_add_iff 1]
  have hα := zero_lt_one.trans ha
  have h := summable_initial_width hb (show 0 < α*c/2 by positivity) v.length
  refine (h.mul_left (K v.length)).congr fun i => ?_
  simp only [LayerScale.upper,box,referenceWidth,inv_pow,div_eq_mul_inv]
  ring

/-- The choices and their conditional estimates can depend on both
threshold and truncation. No fourth-order estimates at positive times
or shape tests are included in the hypotheses. -/
theorem finite_choices (ha : 1 < α) (hu : α < 2) (hb : 0 < b)
    (hf : 0 < first) (hf' : first ≤ 1) (hK : ∀ m, 1 ≤ K m)
    (hc : 0 < c) (hc' : c ≤ 1) (hC : 1 ≤ C) (hr : room α b c)
    (hd : d.good) (ht : 0 ≤ τ) (ht' : τ ≤ 1) (h₀ : 0 < c₀)
    (hl : laws d α b c C τ c₀)
    (steps : ∀ m : ℕ, ∃ n ≥ m, ∃ B ≥ (m:ℝ),
      ∃ (s : Domain α b first c C K → Wave → Smooth → Prop)
        (r : ℕ → Domain α b first c C K → Stage b → Wave → Smooth → Prop),
      firstChoice (seedRule (box b first K) s) d b τ ∧
      (∀ i, i+1 ≤ n → nextChoice (stepRule (box b first K) r) d α c C τ c₀ i) ∧
      ∀ p : ℕ → Entry (Domain α b first c C K) b,
        phased (box b first K) s r d α c C τ c₀ n p →
        ∀ x, agrees n p x → FiniteHistory.physical ha hu n B x (T b) →
          ‖((p n).y x).M (T b) - matrix ha hu.le B (T_pos b) n x n (T b)‖
            ≤ c/2 * H b n) :
    ∃ f : Smooth, ∃ (N : ℕ → ℕ) (x : ℕ → Domain α b first c C K),
      Tendsto N atTop atTop ∧ Tendsto (fun n => datum (N n) (x n)) atTop (𝓝 f) ∧
      ∃ R ≤ T b, BlowupAt α R (center f.val) := by
  have hα := zero_lt_one.trans ha
  have h (m : ℕ) : ∃ n ≥ m, ∃ B ≥ (m:ℝ), ∃ x : Domain α b first c C K,
      FiniteHistory.physical ha hu n B x (T b) →
        c/2 * H b n ≤ ‖matrix ha hu.le B (T_pos b) n x n (T b)‖ := by
    obtain ⟨n,hn,B,hB,s,r,hs,hr',hp⟩ := steps m
    obtain ⟨p,hp'⟩ := exists_chain hd hα ht ht' h₀ hl hs hr'
    obtain ⟨F,hF,hA,hx⟩ := makeUpdate hα hb hC hr hp'
    obtain ⟨x,hx'⟩ := Schauder.trial_fixed_point (box_nonempty hf hf' hK b)
      (lower_le_upper hα hc' hC) F hF hA
    refine ⟨n,hn,B,hB,x,fun he => ?_⟩
    have hi := ((hp'.2.1 n le_rfl).2 x).final
    have hj := hp p hp' x (hx x hx') he
    linarith only [hi,hj,norm_le_norm_sub_add (((p n).y x).M (T b))
      (matrix ha hu.le B (T_pos b) n x n (T b))]
  choose N hN B hB x h using h
  have hnt : Tendsto N atTop atTop := tendsto_atTop_mono hN tendsto_id
  have hbt : Tendsto B atTop atTop := tendsto_atTop_mono hB (tendsto_natCast_atTop_atTop (R := ℝ))
  have hw (v : List Bool) := Schauder.assembled_bound (W := box b first K)
    (hi := LayerScale.upper α b first c)
    (show 0 ≤ LayerScale.lower α b first C from fun _ => (LayerScale.lower_pos hf).le) v
      (summable_caps (first := first) (K := K) ha hb hc v)
  have hj : SmoothLimit.BoundedJets (fun n => datum (N n) (x n)) :=
    fun v => ⟨_,fun n => hw v (Finset.range (N n+1)) (x n)⟩
  obtain ⟨f,φ,hφ,hf⟩ := hj.subsequence
  have hnt' := hnt.comp hφ.tendsto_atTop
  refine ⟨f,N ∘ φ,x ∘ φ,hnt',hf,?_⟩
  exact converging ha hu (hbt.comp hφ.tendsto_atTop)
    (((tendsto_H hb).comp hnt').const_mul_atTop (show 0 < c/2 by positivity))
    (N := N ∘ φ) (x := x ∘ φ) hf (fun n => h (φ n))

end GsqgSingular.Causal.Observed.Obstruction

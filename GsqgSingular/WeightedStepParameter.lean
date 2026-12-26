/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.WeightedStepLattice
public import GsqgSingular.PropagatorJetWindow
public import GsqgSingular.PropagatorZeroSource

@[expose] public section

/-!
# Dependence on the clock with the frozen endpoint data fixed

At a positive mode there is no change of branch as the clock varies.
The derivative is only taken on the actual interval. We compare all
paths on the common interval, with the constant extension of the output
and the zero extension of the input.
-/

noncomputable section
namespace GsqgSingular.WeightedStep

open Set Filter MeasureTheory Propagator Hyperplane Horizontal.VerticalJet
open Band (Scales density)
open scoped Topology

variable {α ε R s δ k e L μ f η r₀ u D : ℝ} {φ : ℝ → ℝ} {M : ℕ}
    [IsProbabilityMeasure (density φ)]
    (w : StripProfile α ε φ) (σ : Scales (α-1) R ε)
    {S : Schedule s 0 δ}
    {U : Graph (density φ) →L[ℝ] Graph (density φ)} {Y : Graph (density φ)}
    (v : Window (density φ) (α-1) R L μ f k η r₀ e S U Y)
    {N X : Course ε M s}

theorem low_line (h : LowInitial w σ v N X) (he : IsResponse w S k N X)
    {G : ℝ → Jet (domain ε) M} (hG : EqOn (extend N) G (Icc s 0)) :
    (S.restrict le_rfl v.ending_mem.2).GraphLine σ w.bump.profile v.freq.1.le Y
      (fun r => w.embed M (G r)) 0 (fun r => w.embed M (extend X r)) := by
  have hs := v.join.1.trans v.join.2
  have hN := embed_integrable w hs N
  have heq := low_solution_eq w σ v h he
  have hg := w.jet_solution σ S (response_solves_for w hs he hG)
  refine ⟨hg.first v.ending_mem,?_,?_⟩
  · obtain ⟨c,hc⟩ := v.fullPath_initial σ w.bump.profile hN
    exact ⟨c,(heq (left_mem_Icc.mpr hs)).trans hc⟩
  · exact (congrArg (graphBracket σ w.bump.profile (graphMap σ w.bump.profile Y))
      (heq v.ending_mem)).trans (v.fullPath_terminal σ w.bump.profile hN)


variable {I : Type*} {l : Filter I} {s' δ' : I → ℝ} (S' : ∀ i, Schedule (s' i) 0 (δ' i))
    {N' X' : ∀ i, Course ε M (s' i)}

def ModeLimit (u : ℝ) (l : Filter I) (X : Course ε M s)
    (X' : ∀ i, Course ε M (s' i)) : Prop :=
  Tendsto (fun i => common u (X' i)) l (𝓝 (common u X)) ∧
  ∀ m : ℕ, ∃ (x : Jet (domain ε) m) (x' : I → Jet (domain ε) m),
    w.embed m x = w.embed M (extend X s) ∧
    (∀ i, w.embed m (x' i) = w.embed M (extend (X' i) (s' i))) ∧
    Tendsto x' l (𝓝 x)

omit [IsProbabilityMeasure (density φ)] in
theorem common_tendsto
    (h : TendstoUniformlyOn (fun i => extendLeft (s' i) (extend (X' i)))
        (extendLeft s (extend X)) l (Icc u 0)) :
    Tendsto (fun i => common u (X' i)) l (𝓝 (common u X)) :=
  ContinuousMap.tendsto_iff_tendstoUniformly.mpr
    (tendstoUniformlyOn_iff_tendstoUniformly_comp_coe.mp h)


theorem ev_cont_positive
    (hs : s ∈ Icc u 0) (hs' : ∀ i, s' i ∈ Icc u 0) (hk : 0 < k)
    (hlam : TendstoUniformlyOn (fun i => extendLeft (s' i) (S' i).lam)
      (extendLeft s S.lam) l (Icc u 0))
    (hshear : TendstoUniformlyOn (fun i => extendLeft (s' i) (S' i).shear)
      (extendLeft s S.shear) l (Icc u 0))
    (hu : Tendsto s' l (𝓝 s))
    (hg : Tendsto (fun i => ∫ r in u..0, ‖extend N r - extend (N' i) r‖) l (𝓝 0))
    (he : IsResponse w S k N X) (he' : ∀ i, IsResponse w (S' i) k (N' i) (X' i))
    (hi : MovingInitial w σ S U Y L f D k N X)
    (hi' : ∀ i, MovingInitial w σ (S' i) U Y L f D k (N' i) (X' i)) :
    ModeLimit w u l X X' := by
  have hN : IntervalIntegrable (extend N) volume u 0 :=
    (zeroExtend_integrable N).intervalIntegrable
  have hN' (i : I) : IntervalIntegrable (extend (N' i)) volume u 0 :=
    (zeroExtend_integrable (N' i)).intervalIntegrable
  have hX := response_solves_for w hs.2 he (G := extend N) (fun _ _ => rfl)
  have hX' (i : I) := response_solves_for w (hs' i).2 (he' i) (G := extend (N' i)) (fun _ _ => rfl)
  rcases lt_or_ge (7/2) k with h|h
  · have hx : Tendsto (fun i => extend (X' i) (s' i)) l (𝓝 (extend X s)) := by
      simp only [hi.1 h,fun i => (hi' i).1 h]
      exact tendsto_const_nhds

    refine ⟨common_tendsto (w.jet_tendstoUniformlyOn S S' hs hs' hk.le (fun _ => hk.le)
      hlam hshear tendsto_const_nhds hu hN hN' hg hX hX' hx), fun m => ?_⟩
    refine ⟨0,fun _ => 0,?_,fun i => ?_,tendsto_const_nhds⟩
    · rw [hi.1 h,map_zero,map_zero]
    · rw [(hi' i).1 h,map_zero,map_zero]
  · obtain ⟨v,hv⟩ := hi.2 h
    choose v' hv' using fun i => (hi' i).2 h
    have ht : v.ending ∈ Icc u 0 := ⟨hs.1.trans v.ending_mem.1,v.ending_mem.2⟩
    have hd := w.ev_cont_selected σ S S' ht ⟨hs.1,v.ending_mem.1⟩
      (fun i => ⟨(hs' i).1,(v' i).ending_mem.1⟩) hk.le hlam hshear hu hN hN' hg hX hX'
      (mul_pos (v.tuned.pos σ w.bump.profile) hk) v.choice
      (low_line w σ v hv he (G := extend N) (fun _ _ => rfl))
      (fun i => low_line w σ (v' i) (hv' i) (he' i) (G := extend (N' i)) (fun _ _ => rfl)) tendsto_const_nhds
    exact ⟨common_tendsto hd.1,hd.2⟩

end GsqgSingular.WeightedStep


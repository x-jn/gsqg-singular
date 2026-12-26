/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.WeightedStepSignLimit

@[expose] public section

/-!
# Complex linearity of the two-ended choice

The initial condition is selected geometrically, rather than imposed
externally. Multiplication by a scalar preserves its line and the
vanishing terminal bracket. Uniqueness then implies homogeneity of
the actual selected response.
-/

noncomputable section
namespace GsqgSingular.WeightedStep

open Set Filter MeasureTheory Propagator Hyperplane Horizontal.VerticalJet
open Band (Scales density)
open scoped ComplexConjugate Topology

variable {α ε R s δ k L f D : ℝ} {φ : ℝ → ℝ} {M : ℕ}
    {w : StripProfile α ε φ} {σ : Scales (α-1) R ε}
    {S : Schedule s 0 δ} {N X : Course ε M s}

theorem extend_smul (z : ℂ) (N : Course ε M s) :
    extend (z • N) = z • extend N := by
  funext t
  by_cases ht : t ∈ Icc s 0
  · rw [Pi.smul_apply,extend_on _ ht,extend_on _ ht]; rfl
  · simp only [extend,dite_eq_right ht,Pi.smul_apply,smul_zero]

theorem barPath_smul (z : ℂ) (N : Course ε M s) :
    barPath (z • N) = conj z • barPath N := by
  refine ContinuousMap.ext fun t => ?_
  exact barJet_smul z (N t)

theorem IsResponse.smul (h : IsResponse w S k N X) (z : ℂ) :
    IsResponse w S k (z • N) (z • X) := by
  intro t ht
  rw [extend_smul,extend_smul,Pi.smul_apply,StripProfile.jetForcing,Pi.smul_apply]
  have hm := map_smul (w.generatorCLM M (S.lam t*k) (S.shear t)) z (extend X t)
  change w.jetField S M k t (z • extend X t) = z • w.jetField S M k t (extend X t) at hm
  rw [hm,smul_comm _ z,← smul_add]
  exact (h t ht).const_smul z

variable [IsProbabilityMeasure (density φ)]

theorem MovingInitial.smul
    {U : Graph (density φ) →L[ℝ] Graph (density φ)} {Y : Graph (density φ)}
    (h : MovingInitial w σ S U Y L f D k N X)
    (he : IsResponse w S k N X) (z : ℂ) :
    MovingInitial w σ S U Y L f D k (z • N) (z • X) := by
  constructor
  · intro hk
    rw [extend_smul,Pi.smul_apply,h.1 hk,smul_zero]
  intro hk
  obtain ⟨v,hv⟩ := h.2 hk
  have hs := v.join.1.trans v.join.2
  have h₀ := low_line w σ v hv he (G := extend N) (fun _ _ => rfl)
  have ht := w.jet_solution σ S
    (response_solves_for w hs (he.smul z) (G := extend (z • N)) (fun _ _ => rfl))
  refine ⟨v,?_⟩
  apply v.fullPath_unique σ w.bump.profile (embed_integrable w hs (z • N)) ht _ _
    (left_mem_Icc.mpr hs)
  · obtain ⟨c,hc⟩ := h₀.line
    refine ⟨z*c,?_⟩
    rw [extend_smul,Pi.smul_apply,map_smul,hc,smul_smul]
    rfl
  · apply mul_left_cancel₀ (show (2:ℂ) ≠ 0 from by norm_num)
    rw [← graphBracket_inner,extend_smul,Pi.smul_apply,map_smul,inner_smul_right,
      graphBracket_inner,h₀.terminal,mul_zero,mul_zero]

variable {U : ℝ → Graph (density φ) →L[ℝ] Graph (density φ)}
    {Y : ℝ → Graph (density φ)} {F : Family ε M s}

theorem SelectedAt.reflection (h : SelectedAt w σ S U Y L f D F) (k : ℝ)
    (N : Course ε M s) : F k N = barPath (F (-k) (barPath N)) := by
  rw [h.2.2.1,barPath_barPath]

theorem SelectedAt.map_smul (h : SelectedAt w σ S U Y L f D F) (hs : s ≤ 0)
    (k : ℝ) (z : ℂ) (N : Course ε M s) : F k (z • N) = z • F k N := by
  have hp (k : ℝ) (hk : 0 < k) (z : ℂ) (X : Course ε M s) :
      F k (z • X) = z • F k X :=
    IsResponse.unique hs (h.1 _ _) ((h.1 _ _).smul z)
      ((h.2.1 k hk _).same ((h.2.1 k hk _).smul (h.1 _ _) z))
  rcases lt_trichotomy k 0 with hk|hk|hk
  · rw [h.reflection k _,h.reflection k N,barPath_smul,hp _ (neg_pos.mpr hk),
      barPath_smul,starRingEnd_self_apply]
  · rw [hk,h.2.2.2,h.2.2.2]
    refine ContinuousMap.ext fun t => ?_
    change (0 : Jet (domain ε) M) = z • (0 : Jet (domain ε) M)
    exact (smul_zero z).symm
  · exact hp k hk z N

theorem SelectedAt.map_sub (h : SelectedAt w σ S U Y L f D F) (hs : s ≤ 0)
    (k : ℝ) (N N' : Course ε M s) : F k (N-N') = F k N - F k N' := by
  rcases lt_trichotomy k 0 with hk|hk|hk
  · rw [h.reflection k _,h.reflection k N,h.reflection k N',barPath_sub,
      moving_sub hs (h.1 (-k)) (h.2.1 _ (neg_pos.mpr hk)),barPath_sub]
  · rw [hk,h.2.2.2,h.2.2.2,h.2.2.2,sub_zero]
  · exact moving_sub hs (h.1 k) (h.2.1 k hk) N N'

omit [IsProbabilityMeasure (density φ)] in
theorem common_self (X : Course ε M s) : common s X = X := by
  refine ContinuousMap.ext fun t => ?_
  rw [common_apply,max_eq_right t.property.1,extend_on _ t.property]

theorem SelectedAt.source_limit (h : SelectedAt w σ S U Y L f D F) (hs : s ≤ 0)
    (k : ℝ) (N : Course ε M s) :
    ModeLimit w s (𝓝 N) (F k N) (s' := fun _ => s) (F k) := by
  have hu (g : ℝ → ℝ) :
      TendstoUniformlyOn (fun _ => g) g (𝓝 N) (Icc s 0) := by
    exact Metric.tendstoUniformlyOn_iff.mpr (fun d hd =>
      Eventually.of_forall fun _ _ _ => by simpa only [dist_self] using hd)
  have hh : Tendsto (fun X : Course ε M s => ‖align s N - X‖) (𝓝 N) (𝓝 0) := by
    change Tendsto (fun X : Course ε M s => ‖common s N - X‖) (𝓝 N) (𝓝 0)
    rw [common_self]
    have hz := ((tendsto_const_nhds (x := N)).sub (tendsto_id (x := 𝓝 N))).norm
    rw [sub_self,norm_zero] at hz
    exact hz
  have hg := zeroExtend_tendsto (u' := fun _ => s) (N' := fun X => X) hs
    tendsto_const_nhds hh
  have ht := ev_cont_signed w σ (fun _ => S) F (fun _ => F) (N' := fun X => X)
    ⟨le_rfl,hs⟩ (fun _ => ⟨le_rfl,hs⟩) k (hu _) (hu _) tendsto_const_nhds hg h (fun _ => h)
  exact ht

theorem SelectedAt.continuous (h : SelectedAt w σ S U Y L f D F) (hs : s ≤ 0)
    (k : ℝ) : Continuous (F k) := by
  refine continuous_iff_continuousAt.mpr fun N => ?_
  have ht := (h.source_limit hs k N).1
  simp only [common_self] at ht
  exact ht

def SelectedAt.toCLM (h : SelectedAt w σ S U Y L f D F) (hs : s ≤ 0) (k : ℝ) :
    Course ε M s →L[ℂ] Course ε M s where
  toFun := F k
  map_add' N X := by
    have hm := h.map_sub hs k (N+X) X
    rw [add_sub_cancel_right] at hm
    exact (sub_eq_iff_eq_add.mp hm.symm)
  map_smul' z N := h.map_smul hs k z N
  cont := h.continuous hs k

theorem SelectedAt.toCLM_apply (h : SelectedAt w σ S U Y L f D F) (hs : s ≤ 0)
    (k : ℝ) (N : Course ε M s) : h.toCLM hs k N = F k N := rfl

end GsqgSingular.WeightedStep


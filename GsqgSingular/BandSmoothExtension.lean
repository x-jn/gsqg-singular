/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.BandSmoothJet
public import GsqgSingular.GraphKernelLinear

@[expose] public section

/-!
# Zero extension after multiplication by the signed density

The zero extension of an arbitrary jet need not be continuous.
All traces of its product with the signed density vanish. This
permits vertical differentiation across the four endpoints.
-/

noncomputable section
open Set MeasureTheory Filter
open scoped ContDiff Topology
namespace GsqgSingular.Band.Smooth
open Horizontal Horizontal.VerticalJet

variable {ε q R : ℝ} {φ : ℝ → ℝ} {m : ℕ} {v : Jet (domain ε) m}

def Vanishing (v : Jet (domain ε) m) : Prop :=
  ∀ n ≤ m, ∀ z ∉ interior (domain ε), value n v z = 0

theorem value_outside (v : Jet (domain ε) m) (n : ℕ) {z : ℝ} (hz : z ∉ domain ε) :
    value n v z = 0 := by simp [value,Compactness.rep,hz]

theorem vanishing_outside (v : Jet (domain ε) m) (n : ℕ) {z : ℝ} (hz : z ∉ domain ε) :
    value n v =ᶠ[𝓝 z] fun _ => 0 := by
  have hc : IsCompact (domain ε) := isCompact_Icc.union isCompact_Icc
  filter_upwards [hc.isClosed.isOpen_compl.mem_nhds hz] with t ht
  exact value_outside v n ht

theorem Vanishing.continuous (hv : Vanishing v) {n : ℕ} (hn : n ≤ m) :
    Continuous (value n v) := by
  refine continuous_iff_continuousAt.mpr fun z => ?_
  by_cases hz : z ∈ domain ε
  · have h₁ : ContinuousWithinAt (value n v) (domain ε) z := continuousOn_rep _ _ z hz
    by_cases hi : z ∈ interior (domain ε)
    · exact h₁.continuousAt (mem_interior_iff_mem_nhds.mp hi)
    have h₂ : ContinuousWithinAt (value n v) (domain ε)ᶜ z :=
      continuousWithinAt_const.congr (fun _ h => value_outside v n h) (hv n hn z hi)
    have h := h₁.union h₂
    rwa [union_compl_self,continuousWithinAt_univ] at h
  exact continuousAt_const.congr (vanishing_outside v n hz).symm

theorem Vanishing.derivative (hv : Vanishing v) (s : Scales q R ε)
    {n : ℕ} (hn : n < m) (z : ℝ) :
    HasDerivAt (value n v) (value (n+1) v z) z := by
  by_cases hz : z ∈ domain ε
  · have h₁ : HasDerivWithinAt (value n v) (value (n+1) v z) (domain ε) z :=
      deriv_component _ _ (domain_geometry s.pos s.thin).1 v hn hz
    by_cases hi : z ∈ interior (domain ε)
    · exact h₁.hasDerivAt (mem_interior_iff_mem_nhds.mp hi)
    have h₂ : HasDerivWithinAt (value n v) (value (n+1) v z) (domain ε)ᶜ z := by
      rw [hv _ hn z hi]
      exact (hasDerivWithinAt_const z _ (0:ℂ)).congr
        (fun _ h => value_outside v n h) (hv _ hn.le z hi)
    have h := h₁.union h₂
    rwa [union_compl_self,hasDerivWithinAt_univ] at h
  rw [value_outside _ _ hz]
  exact (hasDerivAt_const z (0:ℂ)).congr_of_eventuallyEq (vanishing_outside v n hz)

theorem Vanishing.whole (hv : Vanishing v) (s : Scales q R ε) :
    ContDiff ℝ m (value 0 v) ∧ ∀ n ≤ m, ∀ z, ‖iteratedDeriv n (value 0 v) z‖ ≤ ‖v‖ := by
  have he (n : ℕ) (hn : n ≤ m) : iteratedDeriv n (value 0 v) = value n v := by
    induction n with
    | zero => exact iteratedDeriv_zero
    | succ n ih =>
      rw [iteratedDeriv_succ,ih (Nat.le_of_succ_le hn)]
      exact funext fun z => (hv.derivative s hn z).deriv
  refine ⟨contDiff_nat_iff_iteratedDeriv.mpr ⟨fun n hn => ?_,fun n hn => ?_⟩,fun n hn z => ?_⟩
  · rw [he n hn]
    exact hv.continuous hn
  · rw [he n hn.le]
    exact fun z => (hv.derivative s hn z).differentiableAt
  rw [he n hn]
  exact (value_le n v z).trans (norm_component_le _ _ _ _)

theorem Vanishing.prod (hv : Vanishing v) (u : Jet (domain ε) m) :
    Vanishing (prodCLM _ _ v u) := by
  intro n hn z hz
  by_cases ht : z ∈ domain ε
  · rw [value,Compactness.rep_of_mem _ ht,component_eq _ _ hn,coord_prod,
      sum_apply]
    refine Finset.sum_eq_zero fun i hi => ?_
    have h₀ := hv i (le_trans (Nat.le_of_lt_succ (Finset.mem_range.mp hi)) hn) z hz
    rw [value,Compactness.rep_of_mem _ ht] at h₀
    simp [h₀]
  exact value_outside _ _ ht

theorem density_jet (s : Scales q R ε) (h : Bump ε φ) (m : ℕ) :
    ∃ v : Jet (domain ε) m, Vanishing v ∧
      ∀ z, value 0 v z = ((-deriv (b φ) z:ℝ):ℂ) := by
  obtain ⟨_,hw⟩ := GraphKernel.signed_profileJet h m
  let w := fun t => (GraphLevel.signedDensity φ t : ℂ)
  have hi := (domain_geometry s.pos s.thin).2
  let v := ofContDiffOn _ m hi w hw.regular.contDiffOn
  have he (n : ℕ) (hn : n ≤ m) (z : ℝ) (hz : z ∈ domain ε) :
      value n v z = iteratedDeriv n w z := by
    rw [value,Compactness.rep_of_mem _ hz,component_eq _ _ hn]
    unfold v
    rw [coord_ofContDiffOn]
    exact iteratedDerivWithin_eq_iteratedDeriv hi
      (hw.regular.of_le (Nat.cast_le.mpr hn)).contDiffAt hz
  refine ⟨v,fun n hn z hz => ?_,fun z => ?_⟩
  · by_cases ht : z ∈ domain ε
    · rw [he n hn z ht]
      exact GraphKernel.weight_vanishes hw.regular hw.support hn hz
    exact value_outside _ _ ht
  rw [(h.b_deriv z).deriv,neg_sub]
  change value 0 v z = w z
  by_cases hz : z ∈ domain ε
  · rw [he 0 (Nat.zero_le _) z hz,iteratedDeriv_zero]
  exact (value_outside _ _ hz).trans (hw.support z hz).symm

theorem scalarWave_extension (s : Scales q R ε) (h : Bump ε φ) (m : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (f : ℝ → ℂ) (M : ℝ), JetBound ε f m M →
      ContDiff ℝ m (scalarWave φ f) ∧ Function.support (scalarWave φ f) ⊆ domain ε ∧
      ∀ n ≤ m, ∀ z, ‖iteratedDeriv n (scalarWave φ f) z‖ ≤ B * M := by
  obtain ⟨v,hv,he⟩ := density_jet s h m
  have hc : 0 ≤ 2^(m+1) - (1:ℝ) := sub_nonneg.mpr (one_le_pow₀ (by norm_num))
  refine ⟨(2^(m+1)-1)*‖v‖,by positivity,?_⟩
  rintro f M ⟨u,hu,hf⟩
  have hid : scalarWave φ f = value 0 (prodCLM _ _ v u) := by
    funext z
    rw [scalarWave,Complex.real_smul,← he z]
    by_cases hz : z ∈ domain ε
    · rw [← hf hz,jet_value _ hz,jet_value _ hz,jet_value _ hz,coord_zero_prod]
      rfl
    rw [value_outside _ _ hz,value_outside _ _ hz,zero_mul]
  rw [hid]
  obtain ⟨ha,hb⟩ := (hv.prod u).whole s
  refine ⟨ha,fun z hz => Classical.byContradiction fun ht => hz (value_outside _ _ ht),fun n hn z => ?_⟩
  exact (hb n hn z).trans ((norm_prodCLM_le _ _ _ _).trans
    (mul_le_mul_of_nonneg_left hu (by positivity)))

end GsqgSingular.Band.Smooth

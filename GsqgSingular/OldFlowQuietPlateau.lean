/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.OldFlowQuietCost
public import GsqgSingular.OldFlowJetDecay
public import GsqgSingular.RecoveryEnergyZone

@[expose] public section

/-!
# The only possible contact for high labels on surviving families

The ODE comparison is used on the full enlarged plateau, before any
improvement in the model error. The bound on the vertical impulse comes
from the Taylor remainder of the physical old velocity and the rapidly
decreasing velocity of younger marks.
-/

noncomputable section
namespace GsqgSingular.OldFlow
open Set Filter MeasureTheory Scales FrameChain FiniteHistory RecoveryEnergy MovingFrame
open TrialUpdate (Domain)
open TrialChoice (Observation)
open RecoveryEnergy.Geometry (localZone cutoff_one tiny tiny_pos tiny_time tiny_le_one MovingBudget)
set_option maxRecDepth 4096
set_option maxHeartbeats 600000

variable {α b first c C V τ B S : ℝ} {K : ℕ → ℝ}

def HorizonRoom (α b : ℝ) : Prop :=
  ∀ i : ℕ, 8*GlobalEnergy.testRadius α b i + 4*(T b * (6*Q b (i+1)^4)) ≤
    localZone α b i

set_option maxHeartbeats 900000 in
theorem Survives.high_budget (h : Survives α b first c C K)
    (ha : 1 < α) (hu : α < 2) (hb : 800 ≤ b) (hf : 0 < first) (hc : 0 < c)
    (hV : 0 < V) (hroom : HorizonRoom α b) :
    ∀ᶠ i : ℕ in atTop, ∀ {B S Λ τ m : ℝ} {N n : ℕ} {J : ℕ → ℝ}
      {x : Domain α b first c C K} {y : ℕ → Stage b} {W : ℕ → Path},
      i < n → ∀ hS : S ≤ T b,
      Quiet b τ V S N n y → Observation ha hu B S Λ n x y →
      TrialInitial.Placed m J n x W → MovingBudget ha hu B n x y hS i := by
  filter_upwards [h.residual ha hu (by linarith) hf hc hV] with i hi
  intro B S Λ τ m N n J x y W hin hs hq ho hp
  have htiny := mul_nonneg (by norm_num : (0:ℝ) ≤ 4) (tiny_pos b i).le
  have h₄ : 0 ≤ 6*Q b (i+1)^4 := by positivity
  refine ⟨localZone α b i,fun _ => 6*Q b (i+1)^4,fun _ => 4*tiny b i,
    ⟨⟨intervalIntegrable_const,fun _ _ => h₄⟩,
      ⟨intervalIntegrable_const,fun _ _ => htiny⟩,?_⟩,?_,?_,
    hp.flat ha hu (by linarith) i hin⟩
  · filter_upwards with t ht z hz hy
    obtain ⟨hshear,hv⟩ := hi hin.le hs hq ho t (Ioo_subset_Icc_self ht)
    have h₁ : 1 ≤ localZone α b i :=
      Real.one_le_rpow (cutoff_one ha hu _ _) (by norm_num)
    have hn : ‖z‖ ≤ localZone α b i := by
      rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]
      exact max_le hz.le (by linarith only [h₁,hy])
    let r := (y i).F.residual (w b i) (Clock.physicalVelocity ha hu.le B (datum n x)) t z
    have he : ‖r‖ ≤ tiny b i := hv z hn
    have h₀ : |shear ((y i).M t) ((y i).F.e t)*z.2| ≤ Q b (i+1)^4 := by
      rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (by linarith only [hy])).trans hshear
    change |shear ((y i).M t) ((y i).F.e t)*z.2 + r.1| ≤ _ ∧ |r.2| ≤ _
    have hr : |r.1| ≤ tiny b i := (norm_fst_le r).trans he
    have hr' : |r.2| ≤ tiny b i := (norm_snd_le r).trans he
    refine ⟨(abs_add_le _ _).trans ?_,?_⟩
    · linarith only [h₀,hr,tiny_le_one b i,one_le_pow₀ (n := 4) (one_le_Q b (i+1))]
    · linarith only [hr',tiny_pos b i]
  · rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul]
    exact le_trans (add_le_add_right (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hs h₄) (by norm_num : (0:ℝ) ≤ 4)) _) (hroom i)
  · rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul]
    linarith only [tiny_time hb i,mul_le_mul_of_nonneg_right hs htiny]

theorem Survives.high_box (h : Survives α b first c C K)
    (ha : 1 < α) (hu : α < 2) (hb : 800 ≤ b) (hf : 0 < first) (hf' : first ≤ 1)
    (hc : 0 < c) (hV : 0 < V) (hroom : HorizonRoom α b) :
    ∀ᶠ i : ℕ in atTop, ∀ {B S Λ τ β m c₀ R c' C' : ℝ} {N n : ℕ} {J : ℕ → ℝ}
      {x : Domain α b first c C K} {y : ℕ → Stage b} {W : ℕ → Path} {f : ℕ → ℝ},
      i < n → 1 ≤ β → LayerScale.Growth b c' C' n (lengths y) →
      TrialInitial.Placed m J n x W → PathWindow ha hu B S Λ β m c₀ R n x y f W →
      Early ha hu B S τ β m V N n x y W →
      Obstruction ha hu B S (β+3) m n x y W i → boxScore ha hu B m n x y W i S = 1 := by
  filter_upwards [h.high_contacts ha hu (by linarith) hf hf' hc hV,
    h.high_budget ha hu hb hf hc hV hroom] with i hj hk
  intro B S Λ τ β m c₀ R c' C' N n J x y W f hi hβ hg hplaced hw he ho
  obtain ⟨hS,hp,_⟩ := hw.1
  rcases hj hi hβ he hS.2 ho with hbox | ⟨z,hz,hz',hne⟩
  · exact hbox
  · have hobs := (hw.2.2.2 S (right_mem_Ioc.mpr hS.1)).1
    have hbud := hk hi hS.2 he.2.1 hobs hplaced
    exact (hne (hbud.flat hp hg hi z hz hz')).elim

end GsqgSingular.OldFlow
end

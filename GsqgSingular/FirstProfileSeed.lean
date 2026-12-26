/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.FirstProfileState
public import GsqgSingular.GlobalEnergyMargin
public import GsqgSingular.RecoveryEnergyFirst
public import GsqgSingular.RecoveryEnergyExterior
public import GsqgSingular.TrialRecover

@[expose] public section

/-!
# First strip on a nested physical prefix

Nesting removes the cell cutoff in the younger scalar. Its Fourier
velocity is used only on the indicated prefix. The initial matching
condition here is an equality of the actual scalar fields.
-/

noncomputable section
namespace GsqgSingular.FirstProfile

open Set Filter MeasureTheory Scales FrameChain
open TrialUpdate (Trials)
open GlobalEnergy (SupBound jet jet_scale jet_le_iterated)
open scoped Real ContDiff

variable {α b δ f γ M B S β c C t : ℝ} {K : ℕ → ℝ} {d : WaveBounds}
  {a g : Path} {Ω : ℕ → Schauder.Window} {n : ℕ} {y : ℕ → Stage b}
  {z : Trials Ω α b δ c C}

theorem State.sup_four (hf : 0 < δ) (H : State α b δ f γ M d K a g)
    (ht : t ∈ Icc 0 (T b)) : SupBound δ 4 (g t) M := by
  intro w hw x
  have hr := H.regular t ht
  rw [jet_scale hr,Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_pos (pow_pos hf _)]
  exact (mul_le_mul_of_nonneg_left (jet_le_iterated hr w x)
    (pow_pos hf w.length).le).trans (H.fifth t ht w.length (by omega) x)

theorem State.test (hf : 0 < δ) (hf' : δ ≤ 1) (H : State α b δ f γ M d K a g)
    (ht : t ∈ Icc 0 (T b)) (x : Point) (hx : x ∈ TrialGap.test) :
    g t (TrialGap.axes (1,0) δ x) = 0 := by
  have he : |(TrialGap.axes (1,0) δ x).2| = δ*x.2 := by
    have hx' : 0 ≤ x.2 := (by norm_num : (0:ℝ) ≤ 3/2).trans hx.2.1
    simp [TrialGap.axes_apply,MovingFrame.rotation_apply,abs_mul,abs_of_pos hf,abs_of_nonneg hx']
  apply H.outside t ht
  · rw [he,mul_comm δ]
    exact mul_le_mul_of_nonneg_right ((by norm_num : (23:ℝ)/20 ≤ 3/2).trans hx.2.1) hf.le
  · rw [he]
    exact (mul_le_mul_of_nonneg_left hx.2.2 hf.le).trans (by linarith [Real.pi_gt_three])

theorem State.inner (H : State α b δ f γ M d K a g) (ht : t ∈ Icc 0 (T b))
    (x : Point) (hx : |x.2| < 11/20 * δ) : g t x = 1 :=
  H.plateau t ht x (by linarith [abs_nonneg x.2])

theorem State.seed (ha : 1 < α) (hu : α < 2)
    (hf : 0 < δ) (hf' : δ ≤ 1) (hs : S ≤ T b) (hm : M ≤ Q b 0 ^ β)
    (hn : RecoveryEnergy.Nested ha hu B S n z y) (h₀ : (Schauder.profile z 0).val = g 0)
    (H : State α b δ f γ M d K (TrialYoung.initialData ha hu.le B n (1/16) z) g) :
    RecoveryEnergy.Seed ha hu B S β n z g (UniformDecay.time (T b) g) := by
  have hsub : Icc 0 S ⊆ Icc 0 (T b) := Icc_subset_Icc_right hs
  have hprod : Icc 0 S ×ˢ cell ⊆ Icc 0 (T b) ×ˢ (univ : Set Point) :=
    Set.prod_mono hsub (subset_univ _)
  refine ⟨fun _ ht => H.regular _ (hsub ht), H.joint.continuousOn.mono hprod,
    (H.joint.time_cont (T_pos b)).mono hprod,?_,h₀,?_,?_,
    fun _ ht => H.test hf hf' (hsub ht)⟩
  · intro t ht x _
    exact (H.joint.time_deriv (hsub (Ioo_subset_Icc_self ht)) x).hasDerivAt
      (Icc_mem_nhds ht.1 (ht.2.trans_le hs))
  · intro t ht x
    have ht' := Ioo_subset_Icc_self ht
    have ht'' := hsub ht'
    have hcut := (TrialYoung.seed_cut hn ht').1
    have he := H.true_velocity t ht'' _ (RecoveryEnergy.younger_regular ha hu.le B n z 0 ht'')
      ((ae_restrict_mem (show MeasurableSet cell from measurableSet_Icc)).mono
        fun _ hx => hcut hx) x
    have hd := he.derivWithin (uniqueDiffOn_Icc (T_pos b) t ht'')
    have hamp : Schauder.amplitude z 0 = δ^α :=
      le_antisymm (z.2 0).property.2 (z.2 0).property.1
    rw [GlobalEnergy.velocity_smul hu.le (H.regular t ht'')] at hd
    rw [UniformDecay.time,hd,hamp,GlobalEnergy.active,Pi.add_apply,add_comm
      (Synthesis.velocity α (TrialYoung.younger ha hu.le B n z 0 t) x),neg_add_cancel]
  · intro t ht w hw x
    exact (H.sup_four hf (hsub ht) w hw x).trans hm

end GsqgSingular.FirstProfile

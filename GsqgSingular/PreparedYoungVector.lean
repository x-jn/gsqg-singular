/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.PreparedYoungTrial
public import GsqgSingular.EarlyProfileJets

@[expose] public section

/-!
# The vector field used for early transport

The windowed field is odd for an even input. On the comparison bands
its values are those of the actual compensated velocity. Every spatial
jet is jointly continuous in the trial, physical time, and position.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff

namespace GsqgSingular.PreparedYoung
open EarlyProfile (CJets Spatial)

variable {α d R : ℝ} {f g : Field} {z : Point}

def vector (α d : ℝ) (f : Field) (z : Point) : Point :=
  (localized α d f false z,localized α d f true z)

theorem vector_smul (α d : ℝ) (f : Field) (z : Point) :
    vector α d f z = ζ z.2 • velocity α d f z := rfl

theorem vector_smooth (ha : 1 < α) (hd : 1 ≤ d) (hi : Integrable f) :
    ContDiff ℝ ∞ (vector α d f) :=
  (localized_smooth ha hd hi false).prodMk (localized_smooth ha hd hi true)

theorem vector_exact (ha : 1 < α) (hd : 1 ≤ d) (hi : Integrable f)
    (hf : narrow f) (hl : 70/100 ≤ |z.2|) (hu : |z.2| ≤ 130/100) :
    vector α d f z = EarlyKernel.Kd α d f z := by
  rw [vector_smul,ζ_one (by linarith) (by linarith),one_smul]
  exact (velocity_exact (z:=z) ha hd hi hf (by linarith)).2

theorem vector_support (α : ℝ) (hd : 1 ≤ d) (hs : confined R f) :
    tsupport (vector α d f) ⊆ Icc (-(d+R),-(7/5)) (d+R,7/5) := by
  refine closure_minimal ?_ isClosed_Icc
  intro z hz
  have hx : |z.1| ≤ d+R := by
    by_contra! h
    exact hz (by rw [vector_smul,velocity_zero α hd hs h,smul_zero])
  have hy : |z.2| ≤ 7/5 := by
    by_contra! h
    exact hz (by rw [vector_smul,ζ_zero (Or.inr h.le),zero_smul])
  rw [Icc_prod_eq]
  exact ⟨abs_le.mp hx,abs_le.mp hy⟩


theorem vector_compact (α : ℝ) (hd : 1 ≤ d) (hs : confined R f) :
    HasCompactSupport (vector α d f) :=
  isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) (vector_support α hd hs)

/-- Differentiate the reflection identity before multiplying by the window. -/
theorem vector_odd (α : ℝ) (hd : 1 ≤ d) (hi : Integrable f)
    (he : ∀ z, f (-z) = f z) : Function.Odd (vector α d f) := by
  intro z
  have ho : velocity α d f (-z) = -velocity α d f z := by
    have hh : potential α d f ∘ (fun y : Point => -y) = potential α d f :=
      funext (potential_even α d he)
    have ht := ((potential_smooth α hd hi).differentiable (by simp) (-z)).hasFDerivAt.comp z
      (hasFDerivAt_id z).neg
    change HasFDerivAt (potential α d f ∘ fun y : Point => -y) _ z at ht
    rw [hh] at ht
    simp [velocity,Synthesis.rotatedGradient,ht.fderiv]
  rw [vector_smul,vector_smul,Prod.snd_neg,ζ_even,ho,smul_neg]

theorem vector_sub (ha : 1 < α) (hd : 1 ≤ d) (hi : Integrable f) (hj : Integrable g) :
    vector α d (f-g) = vector α d f - vector α d g := by
  funext x
  rw [vector,localized_sub ha hd hi hj,localized_sub ha hd hi hj]
  rfl

theorem vector_norm (ha : 1 < α) (hd : 1 ≤ d) (hi : Integrable f) (n : ℕ)
    (z : Point) :
    ‖iteratedFDeriv ℝ n (vector α d f) z‖ =
      max ‖iteratedFDeriv ℝ n (localized α d f false) z‖
        ‖iteratedFDeriv ℝ n (localized α d f true) z‖ := by
  unfold vector
  rw [iteratedFDeriv_prodMk (i:=n) (x:=z) (localized_smooth ha hd hi false).contDiffAt
    (localized_smooth ha hd hi true).contDiffAt (by simp),ContinuousMultilinearMap.opNorm_prod]


theorem vector_bound (ha : 1 < α) (hd : 1 ≤ d) (hi : Integrable f) (n : ℕ)
    (z : Point) :
    ‖iteratedFDeriv ℝ n (vector α d f) z‖ ≤ charge ha n * size f := by
  rw [vector_norm ha hd hi]
  exact max_le ((localized_bound ha hd hi false n).uniform z)
    ((localized_bound ha hd hi true n).uniform z)

theorem vector_sub_bound (ha : 1 < α) (hd : 1 ≤ d) (hi : Integrable f)
    (hj : Integrable g) (n : ℕ) (z : Point) :
    ‖iteratedFDeriv ℝ n (vector α d f) z - iteratedFDeriv ℝ n (vector α d g) z‖ ≤
      charge ha n * size (f-g) := by
  have h := vector_bound ha hd (hi.sub hj) n z
  rw [vector_sub ha hd hi hj,iteratedFDeriv_sub_apply
    ((vector_smooth ha hd hi).of_le (by simp)).contDiffAt
    ((vector_smooth ha hd hj).of_le (by simp)).contDiffAt] at h
  exact h

theorem vector_L2 (ha : 1 < α) (hd : 1 ≤ d) (hi : Integrable f) (n : ℕ) :
    let D := iteratedFDeriv ℝ n (vector α d f)
    Integrable (fun z => ‖D z‖^2) ∧ (∫ z, ‖D z‖^2) ≤ (2 * charge ha n * size f)^2 := by
  have h := (localized_bound ha hd hi false n).add (localized_bound ha hd hi true n)
  rw [← add_mul,← two_mul] at h
  refine (h.apply (H:=fun z => ‖iteratedFDeriv ℝ n (vector α d f) z‖)
    (fun _ => norm_nonneg _) ((vector_smooth ha hd hi).continuous_iteratedFDeriv
      (by simp)).norm ?_).square
  intro z
  rw [vector_norm ha hd hi]
  exact max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))


variable {T : ℝ} {X : Type*} [TopologicalSpace X] {a : X → Path}

theorem vector_jets (ha : 1 < α) (hd : 1 ≤ d) (hi : TrialYoung.UniformL1 T a)
    (m : ℕ) :
    CJets m (fun p : X × Icc 0 T => vector α d (a p.1 p.2)) := by
  refine ⟨fun p => (vector_smooth ha hd (hi.1 p.1 _ p.2.property)).of_le (by simp),?_⟩
  intro n _
  apply continuous_iff_continuousAt.mpr
  intro p
  rw [Metric.continuousAt_iff']
  intro ε hε
  have hs := hi.1 p.1.1 _ p.1.2.property
  have hp : 0 < charge ha n + 1 := add_pos_of_nonneg_of_pos (charge_nonneg _ _) one_pos
  have hh : ∀ᶠ z : (X × Icc 0 T) × Point in 𝓝 p,
      size (a z.1.1 z.1.2 - a p.1.1 p.1.2) < (ε/2)/(charge ha n + 1) :=
    source_joint (p:=𝓝 p) (u:=fun z => z.1.1) (s:=fun z => z.1.2)
      hi continuous_fst.fst.continuousAt continuous_fst.snd.continuousAt
      (div_pos (half_pos hε) hp)
  have hc : Continuous (fun z : (X × Icc 0 T) × Point =>
      iteratedFDeriv ℝ n (vector α d (a p.1.1 p.1.2)) z.2) :=
    ((vector_smooth ha hd hs).continuous_iteratedFDeriv (by simp)).comp continuous_snd
  filter_upwards [hh,Metric.continuousAt_iff'.mp
    (hc.continuousAt (x:=p)) (ε/2) (half_pos hε)] with z hz hz'
  refine (dist_triangle _ (iteratedFDeriv ℝ n (vector α d (a p.1.1 p.1.2)) z.2) _).trans_lt ?_
  refine (add_lt_add ?_ hz').trans_eq (add_halves ε)
  rw [dist_eq_norm]
  refine (vector_sub_bound ha hd (hi.1 z.1.1 _ z.1.2.property) hs n z.2).trans_lt ?_
  exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
    (size_nonneg _)).trans_lt ((lt_div_iff₀' hp).mp hz)


theorem spatial (ha : 1 < α) (hd : 1 ≤ d) (hi : TrialYoung.UniformL1 T a)
    (x : X) (m : ℕ) {S : ℝ} (hs : S ≤ T) :
    Spatial S m (fun t => vector α d (a x t)) := by
  have h := vector_jets ha hd hi m
  let e : Icc 0 S → Icc 0 T := fun t => ⟨t,Icc_subset_Icc_right hs t.property⟩
  have he : Continuous e := continuous_subtypeVal.subtype_mk
    (fun t => Icc_subset_Icc_right hs t.property)
  apply EarlyProfile.spatial_iff.mpr
  refine ⟨fun t => h.slice (x,e t),fun n hn => ?_⟩
  have hc : Continuous (fun z : Icc (0:ℝ) S × Point => ((x,e z.1),z.2)) :=
    ((continuous_const.prodMk (he.comp continuous_fst)).prodMk continuous_snd)
  exact (h.jet n hn).comp hc

theorem vector_trial (ha : 1 < α) (hd : 1 ≤ d) (hi : TrialYoung.UniformL1 T a)
    (x : X) (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ v in 𝓝 x, ∀ t ∈ Icc 0 T, ∀ z,
      ‖iteratedFDeriv ℝ n (vector α d (a v t)) z -
        iteratedFDeriv ℝ n (vector α d (a x t)) z‖ < ε := by
  have hp : 0 < charge ha n + 1 := add_pos_of_nonneg_of_pos (charge_nonneg _ _) one_pos
  filter_upwards [hi.2.2 x _ (div_pos hε hp)] with v hv t ht z
  refine (vector_sub_bound ha hd (hi.1 v t ht) (hi.1 x t ht) n z).trans_lt ?_
  exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
    (size_nonneg _)).trans_lt ((lt_div_iff₀' hp).mp (hv t ht))

end GsqgSingular.PreparedYoung


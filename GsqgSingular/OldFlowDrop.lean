/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.OldFlowShape
public import GsqgSingular.OldFlowCompact

@[expose] public section

/-!
# The true scalar records every layer of a physical prefix

Even before the terminal time the common maximum prevents cancellation
of the deficit from any chosen layer. The observation uses only shape
information in that prefix.
-/

noncomputable section
namespace GsqgSingular.OldFlow
open Set Filter Scales LayerScale FiniteHistory
open TrialUpdate (Domain)
open StripLimit (FlatDrop Shape)
open scoped Topology
set_option maxRecDepth 4096

variable {α b first c C A B D S m β : ℝ} {n i : ℕ}
    {ha : 1 < α} {hu : α < 2} {K J : ℕ → ℝ}
    {x : Domain α b first c C K} {y : ℕ → FrameChain.Stage b}
    {g : Path} {W : ℕ → Path}

theorem sum_drop {a d : ℕ → ℝ} {q : ℕ → Field} {f : Field}
    (hp : ∀ z, f z = ∑ j ∈ Finset.range (n+1), a j * q j z)
    (hA : ∀ j, 0 ≤ a j) (hd : ∀ j ≤ n, 0 < d j)
    (h : ∀ j ≤ n, FlatDrop (q j) (d j) (1/2) 3) :
    (f =ᶠ[𝓝 (0:Point)] fun _ => f 0) ∧
    ∀ i ≤ n, Terminal.AreaDrop f (a i) (d i) (1/2) 3 := by
  constructor
  · have he : ∀ᶠ z in 𝓝 (0:Point), ∀ j ∈ Finset.range (n+1), q j z = q j 0 := by
      apply (eventually_all_finset _).mpr
      intro j hj
      have hj' := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
      have hδ : PV.radius 0 < 1/2 * d j := by
        simpa [PV.radius,PV.sqLen] using mul_pos (by norm_num : (0:ℝ) < 1/2) (hd j hj')
      exact (PV.radius_continuous.continuousAt.eventually (gt_mem_nhds hδ)).mono (h j hj').2.2
    filter_upwards [he] with z hz
    rw [hp z,hp 0]
    exact Finset.sum_congr rfl (fun j hj => congrArg (a j * ·) (hz j hj))
  intro i hi
  obtain ⟨_,E,hE,harea,hgap⟩ := (h i hi).1
  refine ⟨?_,E,hE,harea,?_⟩
  · intro z
    rw [hp z,hp 0]
    exact Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_left
      ((h j (Nat.le_of_lt_succ (Finset.mem_range.mp hj))).1.1 z) (hA j)
  intro z hz
  refine ⟨(hgap z hz).1,?_⟩
  rw [hp 0,hp z,← Finset.sum_sub_distrib]
  refine le_trans ?_ (Finset.single_le_sum (f := fun j => a j * q j 0 - a j * q j z)
    (fun j hj => sub_nonneg.mpr (mul_le_mul_of_nonneg_left
      ((h j (Nat.le_of_lt_succ (Finset.mem_range.mp hj))).1.1 z) (hA j)))
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hi)))
  rw [← mul_sub,← mul_one_div]
  exact mul_le_mul_of_nonneg_left (hgap z hz).2 (hA i)

theorem window_drop (h : FirstWindow ha hu B S D m n x y W)
    (hb : 800 ≤ b) (hm : 1 ≤ m) (hf : 0 < first) (hf' : first ≤ 1)
    (hW : ∀ i < n, TrialChoice.Unscaled b A J (W i))
    (hseed : RecoveryEnergy.Seed ha hu B S β n x g (UniformDecay.time (T b) g))
    {t : ℝ} (ht : t ∈ Icc 0 S) :
    let f := Clock.transported ha hu.le B (datum n x) t
    (f =ᶠ[𝓝 (0:Point)] fun _ => f 0) ∧
    ∀ i ≤ n, Terminal.AreaDrop f (Schauder.amplitude x i)
      (RecoveryEnergy.span y first t i) (1/2) 3 := by
  have hshape := h.shape hb hm hf hf' hW hseed
  obtain ⟨hS,_⟩ := h
  have ht' := Icc_subset_Icc_right hS.2 ht
  have hδ (i : ℕ) : 0 < RecoveryEnergy.span y first t i :=
    width_pos hf (fun j _ => (y j).F.positive _ ht')
  exact sum_drop (q := fun i => strip ha hu.le B (T_pos b) n x i t)
    (d := RecoveryEnergy.span y first t) (a := Schauder.amplitude x)
    (superposition ha hu.le B (T_pos b) n x ht')
    (fun i => (RecoveryEnergy.amplitude_pos hf x i).le) (fun i _ => hδ i)
    (fun i hi => (hshape i hi t ht).flatDrop (StripLimit.strip_range ha hu B (T_pos b) n x i ht')
      (by norm_num) (hδ i))

set_option maxHeartbeats 800000 in
theorem Survives.uniform_drop (h : Survives α b first c C K)
    (ha : 1 < α) (hu : α < 2) (hb : 800 ≤ b) (hf : 0 < first) (hf' : first ≤ 1)
    (hc : 0 < c) (N : ℕ) :
    ∃ M > 0, ∀ {n : ℕ} {B S D m A β c' C' : ℝ} {J : ℕ → ℝ}
      {x : Domain α b first c C K} {y : ℕ → FrameChain.Stage b}
      {g : Path} {W : ℕ → Path},
      1 ≤ m → LayerScale.Growth b c' C' n (FrameChain.lengths y) →
      FirstWindow ha hu B S D m n x y W →
      (∀ i < n, TrialChoice.Unscaled b A J (W i)) →
      RecoveryEnergy.Seed ha hu B S β n x g (UniformDecay.time (T b) g) →
      ∀ t ∈ Icc 0 S, ∀ i ≤ n,
        Schauder.amplitude x i ≤ M * (RecoveryEnergy.span y first t i)^N := by
  have hb' : 0 < b := by linarith
  obtain ⟨M,hM,hj⟩ := h.jets ha hu hb' hf hc N
  refine ⟨4*M*6^N,by positivity,?_⟩
  intro n B S D m A β c' C' J x y g W hm hg hw hW hseed t ht i hi
  obtain ⟨hflat,hdrop⟩ := window_drop hw hb hm hf hf' hW hseed ht
  obtain ⟨hS,_⟩ := hw
  have ht' := Icc_subset_Icc_right hS.2 ht
  have hδ := hg.width hf hi ht'
  have hδ' := current_width hb' hf' hg hi ht'
  have hbd := flat_drop_bound (f := Clock.state ha hu.le B (datum n x) t)
    (δ := RecoveryEnergy.span y first t i) hM.le hflat (hj n x B t ht') hδ hδ' (hdrop i hi)
  rwa [mul_pow,← mul_assoc] at hbd

end GsqgSingular.OldFlow
end

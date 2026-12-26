/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.PreparedOldFrechet

@[expose] public section

/-!
# Smooth truncation in the vertical coordinate

The support may be any closed sub-band of |Y| ≤ 2. The estimates use
the full Fréchet norms of the window. Neither time derivatives of the
input nor spatial bounds for the polynomial away from the disc occur.
-/

noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace GsqgSingular.PreparedOld
open GlobalEnergy Causal.Exterior

variable {η : Field} {f g : Point → Point} {M : ℝ} {A : ℕ → ℝ}

def mask (η : Field) (f : Point → Point) (z : Point) : Point := η z • f z

def maskCost (A : ℕ → ℝ) (n : ℕ) :=
  ∑ j ∈ Finset.range (n+1), (n.choose j:ℝ) * A j * 2^(n-j)

theorem maskCost_nonneg (hA : ∀ j, 0 ≤ A j) (n : ℕ) : 0 ≤ maskCost A n :=
  Finset.sum_nonneg fun j _ => mul_nonneg
    (mul_nonneg (Nat.cast_nonneg _) (hA j)) (by positivity)

theorem mask_smooth (hη : ContDiff ℝ ∞ η) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (mask η f) := hη.smul hf

theorem mask_bound (hη : ContDiff ℝ ∞ η) (hA : ∀ j, 0 ≤ A j)
    (hηA : ∀ j z, ‖iteratedFDeriv ℝ j η z‖ ≤ A j)
    (hηS : ∀ z : Point, 2 < |z.2| → η z = 0)
    (hf : ContDiff ℝ ∞ f) (hM : 0 ≤ M)
    (hb : ∀ w, ∀ z : Point, |z.2| ≤ 2 → ‖ambient w f z‖ ≤ M) (n : ℕ) (z : Point) :
    ‖iteratedFDeriv ℝ n (mask η f) z‖ ≤ maskCost A n * M := by
  by_cases hy : |z.2| ≤ 2
  · refine (norm_iteratedFDeriv_smul_le hη hf z (n := n) (by simp)).trans ?_
    rw [maskCost,Finset.sum_mul]
    apply Finset.sum_le_sum
    intro j _
    rw [mul_assoc _ ((2:ℝ)^(n-j))]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (hηA j z) (Nat.cast_nonneg _))
      (operator_bound hf _ hM (fun w _ => hb w z hy)) (norm_nonneg _)
      (mul_nonneg (Nat.cast_nonneg _) (hA j))
  · have he : mask η f =ᶠ[𝓝 z] fun _ => (0:Point) := by
      filter_upwards [continuous_snd.abs.continuousAt.eventually
        (lt_mem_nhds (not_le.mp hy))] with u hu
      rw [mask,hηS u hu,zero_smul]
    rw [(he.iteratedFDeriv ℝ n).eq_of_nhds]
    simpa using mul_nonneg (maskCost_nonneg hA n) hM

theorem mask_diff (hη : ContDiff ℝ ∞ η) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (n : ℕ) (z : Point) :
    ‖iteratedFDeriv ℝ n (mask η f) z - iteratedFDeriv ℝ n (mask η g) z‖ ≤
      ∑ j ∈ Finset.range (n+1), (n.choose j:ℝ) * ‖iteratedFDeriv ℝ j η z‖ *
        ‖iteratedFDeriv ℝ (n-j) f z - iteratedFDeriv ℝ (n-j) g z‖ := by
  have he : mask η f - mask η g = mask η (f-g) := funext fun _ => (smul_sub _ _ _).symm
  rw [← iteratedFDeriv_sub_apply ((mask_smooth hη hf).of_le (by simp)).contDiffAt
    ((mask_smooth hη hg).of_le (by simp)).contDiffAt,he]
  refine (norm_iteratedFDeriv_smul_le hη (hf.sub hg) z (n := n) (by simp)).trans_eq ?_
  apply Finset.sum_congr rfl
  intro j _
  rw [show (fun t => f t - g t) = f-g from rfl,
    iteratedFDeriv_sub_apply (hf.of_le (by simp)).contDiffAt (hg.of_le (by simp)).contDiffAt]

variable {X : Type*} [TopologicalSpace X] {F : X → Point → Point} {p : X → Point}

theorem mask_continuous (hη : ContDiff ℝ ∞ η) (hF : ∀ t, ContDiff ℝ ∞ (F t))
    (hp : Continuous p) (hw : ∀ w : Word, Continuous fun t => ambient w (F t) (p t))
    (n : ℕ) : Continuous fun t => iteratedFDeriv ℝ n (mask η (F t)) (p t) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  let u (s : X) := ∑ j ∈ Finset.range (n+1), (n.choose j:ℝ) *
    ‖iteratedFDeriv ℝ j η (p s)‖ *
    ‖iteratedFDeriv ℝ (n-j) (F s) (p s) - iteratedFDeriv ℝ (n-j) (F t) (p s)‖
  let v (s : X) := ‖iteratedFDeriv ℝ n (mask η (F t)) (p s) -
    iteratedFDeriv ℝ n (mask η (F t)) (p t)‖
  have hu : Continuous u := by
    refine continuous_finsetSum _ fun j _ =>
      (continuous_const.mul ((hη.continuous_iteratedFDeriv (by simp)).comp hp).norm).mul ?_
    exact ((operator_continuous hF hw (n-j)).sub
      (((hF t).continuous_iteratedFDeriv (by simp)).comp hp)).norm
  have hv : Continuous v := (((((mask_smooth hη (hF t)).continuous_iteratedFDeriv
    (by simp)).comp hp).sub continuous_const)).norm
  rw [ContinuousAt,tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (g := fun s => u s + v s) (fun _ => norm_nonneg _) ?_ ?_
  · intro s
    refine (norm_sub_le_norm_sub_add_norm_sub _
      (iteratedFDeriv ℝ n (mask η (F t)) (p s)) _).trans ?_
    exact add_le_add (mask_diff hη (hF s) (hF t) n (p s)) le_rfl
  · have he : u t + v t = 0 := by simp [u,v]
    rw [← he]
    exact (hu.add hv).continuousAt

theorem mask_local_uniform {Y : Type*} [TopologicalSpace Y] [CompactSpace Y]
    {U : X → Y → Point → Point} {r : X → Y → Point}
    (hη : ContDiff ℝ ∞ η) (hU : ∀ t a, ContDiff ℝ ∞ (U t a))
    (hr : Continuous fun b : X × Y => r b.1 b.2)
    (hw : ∀ w : Word, Continuous fun b : X × Y => ambient w (U b.1 b.2) (r b.1 b.2))
    (n : ℕ) (t : X) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ s in 𝓝 t, ∀ a, ‖iteratedFDeriv ℝ n (mask η (U s a)) (r s a) -
      iteratedFDeriv ℝ n (mask η (U t a)) (r t a)‖ < ε := by
  have h := mask_continuous (F := fun b : X × Y => U b.1 b.2)
    (p := fun b => r b.1 b.2) hη (fun b => hU _ _) hr hw n
  let u := ContinuousMap.curry (⟨_,h⟩ : C(X × Y,_))
  have ht : Continuous (fun s => dist (u s) (u t)) := u.continuous.dist continuous_const
  have hh : ∀ᶠ s in 𝓝 t, dist (u s) (u t) < ε :=
    ht.continuousAt.eventually (gt_mem_nhds (by simpa using hε))
  filter_upwards [hh] with s hs a
  rw [← dist_eq_norm_sub]
  exact lt_of_le_of_lt (ContinuousMap.dist_apply_le_dist (f := u s) (g := u t) a) hs

end GsqgSingular.PreparedOld

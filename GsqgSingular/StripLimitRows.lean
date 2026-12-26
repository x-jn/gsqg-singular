/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.StripLimitPoint
public import GsqgSingular.StripLimitSymmetry

@[expose] public section

/-!
# Passage from physical rows with only the fourth derivative bound

The hypotheses do not include any bounds on derivatives of the
limiting datum or on its lifespan. Initial compactness is required
only for the summed scalar. Evenness at time zero alone suffices for
the symmetry conclusion.
-/

noncomputable section
open Set Filter
namespace GsqgSingular.StripLimit
open SmoothStability SmoothLimit Scales LayerScale Terminal

variable {α b first c C r R γ Γ A : ℝ} {g : Rows} {q : Profile} {θ : ℕ → Path}
variable {u : ℕ → Velocity} {f : ℕ → Smooth}

/-- The local fractional contribution, including the scalar amplitude,
at every point inside the half-sized plateau. -/
theorem contribution_at (ha : 1 < α) (hu : α < 2)
    (hf : 0 < first) (hr : 0 < r) (hR : 0 < R)
    (he : Expansion (T b) (amplitudes α b first g) q θ)
    (hg : ∀ n, Growth b c C n (g n)) (hq : Geometry b first r R g q)
    {n i : ℕ} (hi : i ≤ n) {t : ℝ} (ht : t ∈ Icc 0 (T b))
    {x : Point} (hx : PV.radius x ≤ (r/2) * width b first (g n) i t) :
    areaConstant α (r/2) (R+r/2) * rate α b (g n) i t ≤
      amplitudes α b first g n i * fractional α (q n i t) x ∧
    amplitudes α b first g n i * fractional α (q n i t) x ≤
      plateauConstant α (r/2) * rate α b (g n) i t := by
  have hT := right_mem_Icc.mpr (T_pos b).le
  have hpos (j : ℕ) (hj : j < i) := (hg n).pos (hj.le.trans hi) hT
  have hp : 0 < amplitudes α b first g n i := amplitude_pos hf hpos
  obtain ⟨h₁,h₂⟩ := (hq n i hi t ht).bounds_at ha hu ((hg n).width hf hi ht) hr hR
    (he.1 n i hi t ht) hx
  rw [← LayerScale.clock α hf hpos (fun _ hj => (hg n).pos (hj.le.trans hi) ht),
    mul_left_comm (areaConstant α (r/2) (R+r/2)), mul_left_comm (plateauConstant α (r/2))]
  exact ⟨mul_le_mul_of_nonneg_left h₁ hp.le, mul_le_mul_of_nonneg_left h₂ hp.le⟩

theorem from_physical_rows (hα : 1 < α) (hu : α < 2) (hb : 40 ≤ b)
    (hc : 0 < c) (hC : 0 < C) (hf : 0 < first) (hr : 0 < r) (hR : 0 < R)
    (hγ : 0 < γ) (hΓ : 0 < Γ) (hA : 0 < A)
    (hs : ∀ n, Solves α (f n).val (T b) (θ n) (u n))
    (he : Expansion (T b) (amplitudes α b first g) q θ)
    (hg : ∀ n, Growth b c C n (g n))
    (hw : ∀ n, EndStretch b γ Γ A n (g n))
    (hi : BoundedJets f)
    (hp : ScaledJets b first g q (Icc 0 (T b)) 4)
    (hq : ∀ n i, i ≤ n → ∀ t ∈ Icc 0 (T b),
      (∀ x, q n i t x ∈ Icc 0 1) ∧ Shape (q n i t) (width b first (g n) i t) r R) :
    SingularLimit α (T b) f θ := by
  have hj := scaledJets_of_four hf he hg (fun n i hi t ht x => by
    have hx := (hq n i hi t ht).1 x
    exact (abs_of_nonneg hx.1).trans_le hx.2) hp
  exact from_lengths_ordered hα hu hb hc hC hf hr hR hγ hΓ hA hs he hg hw hi hp hj
    (fun n i h t ht => (hq n i h t ht).2.flatDrop (hq n i h t ht).1 hr ((hg n).width hf h ht))

theorem SingularLimit.even_profiles (h : SingularLimit α (T b) f θ)
    (hα : 1 < α) (hu : α ≤ 2) {a : Amplitude}
    (hs : ∀ n, Solves α (f n).val (T b) (θ n) (u n))
    (he : Expansion (T b) a q θ)
    (hq : ∀ n i, i ≤ n → Function.Even (q n i 0)) : SymmetricSingularity α (T b) := by
  refine h.even hα hu (fun n x => ?_)
  rw [← (hs n).initial, he.2 n 0 (left_mem_Icc.mpr (T_pos _).le),
    he.2 n 0 (left_mem_Icc.mpr (T_pos _).le)]
  refine Finset.sum_congr rfl (fun i hi => ?_)
  rw [hq n i (Nat.le_of_lt_succ (Finset.mem_range.mp hi)) x]

end GsqgSingular.StripLimit

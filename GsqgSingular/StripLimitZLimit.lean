/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.StripLimitZKernel

@[expose] public section

/-!
# Convergence of minus curl before the terminal face

At any fixed positive remaining time the convergence is a consequence
of smooth dependence on the uncentered data. The mean shift leaves the
velocity unchanged. No limiting individual strip is required.
-/

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace GsqgSingular.StripLimit
open SmoothStability SmoothLimit Terminal

variable {α T S : ℝ} {f : ℕ → Smooth} {p : Smooth} {θ : ℕ → Path}
variable {u : ℕ → Velocity} {χ : Path} {v : Velocity} {φ : ℕ → ℕ}

private theorem partial_limit {η : ℕ → Path} {ψ : Path} (h : UniformMixed S η ψ)
    {t : ℝ} (ht : t ∈ Icc 0 S) (b : Bool) :
    Tendsto (fun n => fderiv ℝ (η n t) 0 (Spatial.dir b)) atTop
      (𝓝 (fderiv ℝ (ψ t) 0 (Spatial.dir b))) := by
  have h₀ : (0:Point) ∈ cell :=
    ⟨⟨neg_nonpos.mpr Real.pi_pos.le,neg_nonpos.mpr Real.pi_pos.le⟩,Real.pi_pos.le,Real.pi_pos.le⟩
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [h 0 [b] ε hε] with n hn
  simpa only [Real.dist_eq, derivative, differential, iteratedDerivWithin_zero] using hn t ht 0 h₀

theorem rotation_limit (h : UniformVelocity S u v) {t : ℝ} (ht : t ∈ Icc 0 S)
    (hu : ∀ n, ContDiff ℝ ∞ (u n t)) (hv : ContDiff ℝ ∞ (v t)) :
    Tendsto (fun n => rotation (u n t) 0) atTop (𝓝 (rotation (v t) 0)) := by
  have ht₁ := (partial_limit h.1 ht true).sub (partial_limit h.2 ht false)
  rw [rotation_eq hv]
  exact ht₁.congr' (Eventually.of_forall fun n => (congrFun (rotation_eq (hu n)) 0).symm)

/-- Keep the observation time fixed while sending the level to infinity. -/
theorem Z_limit (ha : 1 < α) (hu : α ≤ 2)
    (hs : ∀ n, Solves α (f n).val T (θ n) (u n))
    (hc : Tendsto (f ∘ φ) atTop (𝓝 p))
    (hm : Maximal α (center p.val) χ v)
    (hl : lifetime α (center p.val) = ENNReal.ofReal T)
    {t : ℝ} (ht : t ∈ Ico 0 T) :
    Tendsto (fun n => Z α (θ (φ n) t)) atTop (𝓝 (Z α (χ t))) := by
  obtain ⟨s, hts, hst⟩ := exists_between ht.2
  have hs₀ := ht.1.trans_lt hts
  have hts' : t ∈ Icc 0 s := ⟨ht.1,hts.le⟩
  have h := hm.solves s hs₀
    (((ENNReal.ofReal_lt_ofReal_iff (hs 0).positive).mpr hst).trans_eq hl.symm)
  have h' := Shift.solves_sub_const h (-mean p.val)
  rw [show (fun x => center p.val x - -mean p.val) = p.val by
    funext x; simp [center]] at h'
  have hr (n : ℕ) := Lifetime.restrict (hs (φ n)) hs₀ hst.le
  have hv := (closed_convergence ha hu hc hr h').2
  have hvt : ContDiff ℝ ∞ (v t) := h.velocitySmooth.comp_contDiff
    ((contDiff_const (c := t)).prodMk contDiff_id) (fun _ => ⟨hts', trivial⟩)
  have hut (n : ℕ) : ContDiff ℝ ∞ (u (φ n) t) := (hr n).velocitySmooth.comp_contDiff
    ((contDiff_const (c := t)).prodMk contDiff_id) (fun _ => ⟨hts', trivial⟩)
  have hlim := rotation_limit hv hts' hut hvt
  rw [Z_eq_rotation ha hu (Lifetime.slice h hts') hvt.continuous (h.law _ hts')]
  refine hlim.congr' (Eventually.of_forall fun n => ?_)
  exact (Z_eq_rotation ha hu (Lifetime.slice (hr n) hts') (hut n).continuous
    ((hr n).law _ hts')).symm

theorem Z_array_limit (ha : 1 < α) (hu : α < 2)
    (hs : ∀ n, Solves α (f n).val T (θ n) (u n))
    {a : Amplitude} {q : Profile} (he : Expansion T a q θ)
    (hc : Tendsto (f ∘ φ) atTop (𝓝 p))
    (hm : Maximal α (center p.val) χ v)
    (hl : lifetime α (center p.val) = ENNReal.ofReal T) :
    ∀ᶠ τ in 𝓝[>] (0:ℝ),
      Tendsto (fun n => a (φ n) 0 * Z α (q (φ n) 0 (T-τ)) +
        ∑ i ∈ Finset.range (φ n), a (φ n) (i+1) * Z α (q (φ n) (i+1) (T-τ)))
        atTop (𝓝 (Z α (χ (T-τ)))) := by
  filter_upwards [Ioc_mem_nhdsGT (hs 0).positive] with τ hτ
  have ht : T-τ ∈ Ico 0 T := ⟨sub_nonneg.mpr hτ.2,sub_lt_self _ hτ.1⟩
  refine (Z_limit ha hu.le hs hc hm hl ht).congr' (Eventually.of_forall fun n => ?_)
  have ht' := Ico_subset_Icc_self ht
  rw [he.Z_sum ha hu _ ht' (Lifetime.slice (hs (φ n)) ht'), Finset.sum_range_succ', add_comm]

end GsqgSingular.StripLimit

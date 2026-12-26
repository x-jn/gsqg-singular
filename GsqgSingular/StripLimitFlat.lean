/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.StripLimitZOrder
public import GsqgSingular.StripLimitJoint
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

@[expose] public section

/-!
# Flatness at the location of the singularity

Every finite level is constant on a neighbourhood of its maximum.
The radii need not be uniform. Convergence of each derivative on each
shorter physical interval passes vanishing of all spatial derivatives
at the single point to the limiting solution.
-/

noncomputable section
open Set Filter
open scoped Topology
namespace GsqgSingular.StripLimit
open SmoothStability SmoothLimit Scales LayerScale

variable {α b first c C r R S : ℝ} {g : Rows} {q : Profile} {θ : ℕ → Path}
variable {u : ℕ → Velocity} {f : ℕ → Smooth} {p : Smooth} {φ : ℕ → ℕ}
variable {χ : Path} {v : Velocity}

def FlatMaximum (S : ℝ) (χ : Path) : Prop :=
  ∀ t ∈ Ico 0 S, (∀ x, χ t x ≤ χ t 0) ∧
    ∀ w : List Bool, w ≠ [] → differential w (χ t) 0 = 0

private theorem flat_step {p : Field} {a : ℝ} (h : p =ᶠ[𝓝 (0:Point)] (fun _ => a))
    (d : Bool) :
    (fun x => fderiv ℝ p x (Spatial.dir d)) =ᶠ[𝓝 (0:Point)] fun _ => (0:ℝ) := by
  have hd : fderiv ℝ p =ᶠ[𝓝 (0:Point)] fderiv ℝ (fun _ : Point => a) := h.fderiv
  filter_upwards [hd] with x hx
  rw [hx, fderiv_const_apply]
  rfl

private theorem flat_zero {p : Field} (h : p =ᶠ[𝓝 (0:Point)] (fun _ => 0))
    (w : List Bool) : differential w p 0 = 0 := by
  induction w generalizing p with
  | nil => exact h.eq_of_nhds
  | cons d w ih => exact ih (flat_step h d)

theorem FlatDrop.flat {p : Field} {δ : ℝ} (h : FlatDrop p δ r R)
    (hr : 0 < r) (hd : 0 < δ) (w : List Bool) (hw : w ≠ []) : differential w p 0 = 0 := by
  have hh : p =ᶠ[𝓝 (0:Point)] (fun _ => p 0) := by
    have hp : PV.radius 0 < r * δ := by simpa [PV.radius,PV.sqLen] using mul_pos hr hd
    exact (PV.radius_continuous.continuousAt.eventually (gt_mem_nhds hp)).mono h.2.2
  cases w with
  | nil => contradiction
  | cons d w => exact flat_zero (flat_step hh d) w

theorem flat_maximum (ha : 1 < α) (hu : α ≤ 2) (hf : 0 < first) (hr : 0 < r)
    (hs : ∀ n, Solves α (f n).val (T b) (θ n) (u n))
    (he : Expansion (T b) (amplitudes α b first g) q θ)
    (hg : ∀ n, Growth b c C n (g n)) (hq : Geometry b first r R g q)
    (hc : Tendsto (f ∘ φ) atTop (𝓝 p))
    (hm : Maximal α (center p.val) χ v)
    (hl : lifetime α (center p.val) = ENNReal.ofReal (T b)) :
    FlatMaximum (T b) χ := by
  intro t ht
  obtain ⟨s, hts, hst⟩ := exists_between ht.2
  have hs₀ := ht.1.trans_lt hts
  have ht' : t ∈ Icc 0 s := ⟨ht.1,hts.le⟩
  have ht'' := Ico_subset_Icc_self ht
  have h := hm.solves s hs₀
    (((ENNReal.ofReal_lt_ofReal_iff (T_pos _)).mpr hst).trans_eq hl.symm)
  have h' := Shift.solves_sub_const h (-mean p.val)
  rw [show (fun x => center p.val x - -mean p.val) = p.val by
    funext x; simp [center]] at h'
  have hlim := (closed_convergence ha hu hc
    (fun n => Lifetime.restrict (hs (φ n)) hs₀ hst.le) h').1
  have hdiff := differential_tendsto hlim ht'
    (fun n => Lifetime.slice (hs (φ n)) ht'') (Lifetime.slice h' ht')
  constructor
  · intro x
    suffices χ t x - -mean p.val ≤ χ t 0 - -mean p.val by linarith only [this]
    refine le_of_tendsto_of_tendsto (hdiff [] x) (hdiff [] 0) (Eventually.of_forall fun n => ?_)
    simp only [differential, he.2 _ t ht'']
    refine Finset.sum_le_sum fun i hi => ?_
    have hi' := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    have hp : 0 < amplitudes α b first g (φ n) i :=
      amplitude_pos hf (fun _ h => (hg _).pos (h.le.trans hi')
        (right_mem_Icc.mpr (T_pos _).le))
    exact mul_le_mul_of_nonneg_left ((hq _ _ hi' t ht'').1.1 x) hp.le
  · intro w hw
    have hzero : differential w (fun x => χ t x - -mean p.val) 0 = 0 := by
      refine tendsto_nhds_unique (hdiff w 0) (tendsto_const_nhds.congr'
        (Eventually.of_forall fun n => ?_))
      have hsum := differential_sum (Finset.range (φ n+1))
        (amplitudes α b first g (φ n)) (fun i => q (φ n) i t)
        (fun i hi => he.1 _ _ (Nat.le_of_lt_succ (Finset.mem_range.mp hi)) t ht'') w
      change 0 = differential w (θ (φ n) t) 0
      rw [funext (he.2 (φ n) t ht''), hsum]
      symm
      refine Finset.sum_eq_zero fun i hi => ?_
      have hi' := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
      rw [(hq _ _ hi' t ht'').flat hr ((hg _).width hf hi' ht'') w hw, mul_zero]
    cases w with
    | nil => contradiction
    | cons d w => simpa only [differential, fderiv_sub_const] using hzero


theorem FlatMaximum.value {p : Field} (h : FlatMaximum S χ)
    (hs : ∀ s : ℝ, 0 < s → s < S → Solves α p s χ v)
    {t : ℝ} (ht : t ∈ Ico 0 S) : χ t 0 = p 0 := by
  obtain ⟨s,hts,hst⟩ := exists_between ht.2
  have hsol := hs s (ht.1.trans_lt hts) hst
  rcases ht.1.eq_or_lt with h₀|hp
  · rw [← h₀,hsol.initial]
  have hc : ContinuousOn (fun r => χ r 0) (Icc 0 t) :=
    hsol.smooth.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun _ hr => ⟨⟨hr.1,hr.2.trans hts.le⟩,trivial⟩)
  have hd (r : ℝ) (hr : r ∈ Ioo 0 t) : HasDerivAt (fun r => χ r 0) 0 r := by
    have ht' := hr.2.trans hts
    have hdir (d : Bool) : fderiv ℝ (χ r) 0 (Spatial.dir d) = 0 :=
      (h r ⟨hr.1.le,hr.2.trans ht.2⟩).2 [d] (by simp)
    refine ((hsol.transport r ⟨hr.1.le,ht'.le⟩ 0).hasDerivAt
      (Icc_mem_nhds hr.1 ht')).congr_deriv ?_
    have h₁ : fderiv ℝ (χ r) 0 (1,0) = 0 := hdir false
    have h₂ : fderiv ℝ (χ r) 0 (0,1) = 0 := hdir true
    rw [EnergyUnique.gradient_components, h₁, h₂, mul_zero, mul_zero, add_zero, neg_zero]
  obtain ⟨_,_,he⟩ := exists_hasDerivAt_eq_slope _ (fun _ => 0) hp hc hd
  change 0 = (χ t 0 - χ 0 0) / (t-0) at he
  rw [hsol.initial, sub_zero, eq_div_iff hp.ne', zero_mul] at he
  exact sub_eq_zero.mp he.symm

theorem FlatMaximum.terminal_value {p z : Field} (h : FlatMaximum S χ) (hS : 0 < S)
    (hs : ∀ s : ℝ, 0 < s → s < S → Solves α p s χ v)
    (hz : TendstoUniformly χ z (𝓝[<] S)) : z 0 = p 0 := by
  refine tendsto_nhds_unique (hz.tendsto_at 0) (tendsto_const_nhds.congr' ?_)
  filter_upwards [Ico_mem_nhdsLT hS] with t ht
  exact (h.value hs ht).symm

end GsqgSingular.StripLimit

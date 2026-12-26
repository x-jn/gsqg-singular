/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.EarlyProfileFamily
public import GsqgSingular.EarlyProfileResult

@[expose] public section

/-!
# Variable terminal times

Apply the fixed-scale contraction on the unit interval. The agreement
with the profile constructed in physical time follows from uniqueness
of the transport equation. The contraction constants and the weights
on the two intervals need not agree.
-/

noncomputable section
open Set
open scoped NNReal ContDiff

namespace GsqgSingular.EarlyProfile

variable {S : ℝ} {K N J G T : ℝ≥0} {ξ : ℝ → ℝ} {k : Point → Point} {d : Input}
  {m : ℕ} {v : Velocity} {W : Path}

def changeTime (S : ℝ) (W : Path) : Path := fun t => W (S*t)

def changeDrift (S : ℝ) (v : Velocity) : Velocity := fun t x => S • v (S*t) x

def Input.normalize (d : Input) (S : ℝ) : Input :=
  ⟨changeDrift S d.V, fun t => S * d.ν (S*t), changeTime S d.Wb, d.g⟩

theorem unit_time (hS : 0 ≤ S) :
    MapsTo (fun t => S*t) (Icc 0 1) (Icc 0 S) :=
  fun _ ht => ⟨mul_nonneg hS ht.1,mul_le_of_le_one_right hS ht.2⟩

theorem normalize_velocity (d : Input) (S : ℝ) (W : Path) (ξ : ℝ → ℝ) (k : Point → Point) :
    velocity (d.normalize S).V (d.normalize S).ν ξ k (d.normalize S).Wb (changeTime S W) =
      changeDrift S (velocity d.V d.ν ξ k d.Wb W) := by
  funext t x
  simp only [velocity,Input.normalize,changeDrift,changeTime,smul_add,smul_smul,mul_assoc]

theorem Transport.normalize (h : Transport S v W) (hS : 0 ≤ S) :
    Transport 1 (changeDrift S v) (changeTime S W) := by
  intro t ht x
  have hd : HasDerivWithinAt (fun s => S*s) S (Icc 0 1) t := by
    simpa only [mul_one] using! (hasDerivWithinAt_id t (Icc 0 1)).const_mul S
  have h' := (h _ (unit_time hS ht) x).scomp t hd (unit_time hS)
  simp only [changeDrift, changeTime, map_smul, ← smul_neg]
  exact h'

theorem Spatial.normalize (h : Spatial S m W) (hS : 0 ≤ S) :
    Spatial 1 m (changeTime S W) := by
  apply spatial_iff.mpr
  exact (spatial_iff.mp h).reindex ((continuous_const.mul continuous_subtypeVal).subtype_mk
    (fun t : Icc (0:ℝ) 1 => unit_time hS t.property))

theorem Admissible.normalize (h : Admissible S W) (hS : 0 ≤ S) :
    Admissible 1 (changeTime S W) := by
  refine ⟨?_, fun _ ht => h.range _ (unit_time hS ht)⟩
  exact h.continuous.comp (((continuous_const.mul continuous_fst.subtypeVal).subtype_mk
    (fun z : Icc (0:ℝ) 1 × Point => unit_time hS z.1.property)).prodMk continuous_snd)

theorem Drift.normalize (h : Drift S K v) (hS : 0 ≤ S) (hT : S ≤ (T : ℝ)) :
    Drift 1 (T * K) (changeDrift S v) := by
  refine ⟨?_, fun t ht => ?_⟩
  · have hf : ContinuousOn (fun z : ℝ × Point => (S*z.1,z.2))
        (Icc (0:ℝ) 1 ×ˢ (univ : Set Point)) :=
      ((continuous_const.mul continuous_fst).prodMk continuous_snd).continuousOn
    exact (continuousOn_const (c := S)).smul (h.continuous.comp hf (fun _ hz => ⟨unit_time hS hz.1,trivial⟩))
  · apply LipschitzWith.of_dist_le_mul
    intro x y
    simp only [changeDrift, NNReal.coe_mul, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg hS]
    rw [← dist_eq_norm, ← dist_eq_norm, mul_assoc]
    exact mul_le_mul hT ((h.lip _ (unit_time hS ht)).dist_le_mul _ _)
      dist_nonneg (NNReal.coe_nonneg T)

theorem Bounds.normalize (h : Bounds S K N J G ξ k d) (hT : S ≤ (T : ℝ)) :
    Bounds 1 (T*K) (T*N) J G ξ k (d.normalize S) := by
  refine ⟨zero_le_one,h.drift.normalize h.time hT,?_,?_,h.cutoff,h.cutoff_le,h.kernel,
    h.support,h.background.normalize h.time,h.terminal,h.range⟩
  · exact continuousOn_const.mul (h.amp.comp (continuous_const.mul continuous_id).continuousOn
      (unit_time h.time))
  · intro t ht
    simp only [Input.normalize, norm_mul, Real.norm_of_nonneg h.time,NNReal.coe_mul]
    exact mul_le_mul hT (h.amp_le _ (unit_time h.time ht)) (norm_nonneg _) (NNReal.coe_nonneg T)

theorem Bounds.profile_normalize (h : Bounds S K N J G ξ k d) (hT : S ≤ (T : ℝ))
    (hv : Spatial S (m+1) d.V) (hξ : ContDiff ℝ (m+1 : ℕ) ξ)
    (hg : ContDiff ℝ (m+1 : ℕ) d.g) :
    EqOn (changeTime S h.profile) (h.normalize hT).profile (Icc 0 1) := by
  refine (h.normalize hT).profile_unique (h.admissible.normalize h.time)
    ((h.profile_spatial hv hξ hg).normalize h.time) ?_ ?_
  · rw [normalize_velocity]
    exact (h.profile_transport hv hξ hg).normalize h.time
  · rw [changeTime,mul_one,h.profile_terminal]
    rfl

theorem Family.profile_variable {P : Type*} [TopologicalSpace P] [FirstCountableTopology P]
    {D : P → Input} {τ : P → ℝ}
    (h : ∀ p, Bounds (τ p) K N J G ξ k (D p)) (hT : ∀ p, τ p ≤ (T : ℝ))
    (hv : ∀ p, Spatial (τ p) (m+1) (D p).V) (hξ : ContDiff ℝ (m+1 : ℕ) ξ)
    (hg : ∀ p, ContDiff ℝ (m+1 : ℕ) (D p).g)
    (hd : Family 1 (fun p => (D p).normalize (τ p))) :
    Continuous (fun z : (P × Icc (0:ℝ) 1) × Point =>
      (h z.1.1).profile (τ z.1.1 * z.1.2) z.2) := by
  have he : (fun z : (P × Icc (0:ℝ) 1) × Point =>
      (h z.1.1).profile (τ z.1.1 * z.1.2) z.2) =
      (fun z : (P × Icc (0:ℝ) 1) × Point =>
      ((h z.1.1).normalize (hT z.1.1)).profile z.1.2 z.2) := by
    funext z
    obtain ⟨⟨p,t⟩,x⟩ := z
    exact congrFun ((h p).profile_normalize (hT p) (hv p) hξ (hg p) t.property) x
  rw [he]
  exact hd.profile_continuous (fun p => (h p).normalize (hT p))

end GsqgSingular.EarlyProfile


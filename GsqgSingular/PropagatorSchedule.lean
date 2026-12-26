module

public import GsqgSingular.PropagatorExterior
public import GsqgSingular.PropagatorSelection
public import GsqgSingular.HyperplaneBand

@[expose] public section

/-! # Exterior dependence of the actual band evolution

The generator is evaluated on the extended wavelength and shear
coefficients. The propagator comparison then applies on the full
horizon, and uniqueness identifies the path on its active interval.
-/

noncomputable section
namespace GsqgSingular.Propagator

open Set MeasureTheory Filter Hyperplane
open scoped Topology
open Band (Scales Profile Space)

variable {ν : Measure ℝ} [IsProbabilityMeasure ν] {q R ε : ℝ}
    (σ : Scales q R ε) (p : Profile ε ν)
    {a b s δ k z : ℝ} (w : Schedule s b δ)

def bandGenerator (u : ℝ × ℝ) : Pair (Space ν) →L[ℝ] Pair (Space ν) :=
  generator (pairRotation _) u.1 (diagonal σ p u.1 u.2)

theorem bandGenerator_continuousOn :
    ContinuousOn (bandGenerator σ p) {u | 0 ≤ u.1} := by
  have hD := Band.formOp_continuousOn σ p (by norm_num : (2:ℝ) ∈ Icc 0 2)
  have hK := Band.formOp_continuousOn σ p (by norm_num : (0:ℝ) ∈ Icc 0 2)
  have hd : ContinuousOn (fun u : ℝ × ℝ => diagonal σ p u.1 u.2) {u | 0 ≤ u.1} :=
    continuousOn_const.clm_comp ((hD.prod_mapL ℝ hK).clm_comp continuousOn_const)
  exact continuousOn_fst.smul (continuousOn_const.clm_comp hd)

def extendSchedule (hs : s ∈ Icc a b) (hk : 0 ≤ k) : Exterior a b where
  lam := extendLeft s w.lam
  shear := extendLeft s w.shear
  k := k
  cont_lam := extendLeft_continuousOn w.cont_lam
  cont_shear := extendLeft_continuousOn w.cont_shear
  nonneg _t ht := mul_nonneg (w.lam_nonneg _
    ⟨le_max_left _ _,max_le hs.2 ht.2⟩) hk

theorem extendSchedule_eq (hs : s ∈ Icc a b) (hk : 0 ≤ k) :
    EqOn ((extendSchedule w hs hk).operator (bandGenerator σ p))
      (w.evolution σ p hk).A (Icc s b) := by
  intro r hr
  change bandGenerator σ p (w.lam (max s r) * k,w.shear (max s r)) = _
  rw [max_eq_right hr.1]
  rfl

variable {I : Type*} {l : Filter I} {s' δ' k' z' : I → ℝ}
    (w' : ∀ i, Schedule (s' i) b (δ' i))

theorem extendSchedule_converges (hs : s ∈ Icc a b) (hs' : ∀ i, s' i ∈ Icc a b)
    (hk : 0 ≤ k) (hk' : ∀ i, 0 ≤ k' i)
    (hlam : TendstoUniformlyOn (fun i => extendLeft (s' i) (w' i).lam)
      (extendLeft s w.lam) l (Icc a b))
    (hshear : TendstoUniformlyOn (fun i => extendLeft (s' i) (w' i).shear)
      (extendLeft s w.shear) l (Icc a b))
    (hf : Tendsto k' l (𝓝 k)) :
    Exterior.Converges (extendSchedule w hs hk)
      (fun i => extendSchedule (w' i) (hs' i) (hk' i)) l :=
  ⟨hlam,hshear,hf⟩

/-- Continuity in the exterior data for the energy path with the actual
generator of the two integral forms. The datum G is the real pair for
i ι N, extended by zero on the left. -/
theorem band_selected_tendstoUniformlyOn
    {G : ℝ → Pair (Space ν)} {G' : I → ℝ → Pair (Space ν)}
    {y : Pair (Space ν)} {y' : I → Pair (Space ν)}
    (hs : s ∈ Icc a b) (hs' : ∀ i, s' i ∈ Icc a b)
    (hk : 0 ≤ k) (hk' : ∀ i, 0 ≤ k' i)
    (hG : IntervalIntegrable G volume a b) (hG' : ∀ i, IntervalIntegrable (G' i) volume a b)
    (hne : y ≠ 0)
    (hlam : TendstoUniformlyOn (fun i => extendLeft (s' i) (w' i).lam)
      (extendLeft s w.lam) l (Icc a b))
    (hshear : TendstoUniformlyOn (fun i => extendLeft (s' i) (w' i).shear)
      (extendLeft s w.shear) l (Icc a b))
    (hg : Tendsto (fun i => ∫ r in a..b, ‖G r - G' i r‖) l (𝓝 0))
    (hf : Tendsto k' l (𝓝 k)) (hu : Tendsto s' l (𝓝 s))
    (hy : Tendsto y' l (𝓝 y)) (hz : Tendsto z' l (𝓝 z)) :
    TendstoUniformlyOn (fun i => extendLeft (s' i) (((w' i).evolution σ p (hk' i)).selected
      (y' i) (z' i) (restrict_integrable (hs' i)
        ((extendSchedule (w' i) (hs' i) (hk' i)).source_integrable (hs.1.trans hs.2) (hG' i)))))
      (extendLeft s ((w.evolution σ p hk).selected y z (restrict_integrable hs
        ((extendSchedule w hs hk).source_integrable (hs.1.trans hs.2) hG)))) l (Icc a b) := by
  let u := extendSchedule w hs hk
  let v := fun i => extendSchedule (w' i) (hs' i) (hk' i)
  have hab := hs.1.trans hs.2
  have hb := bandGenerator_continuousOn σ p
  have h := extendSchedule_converges w w' hs hs' hk hk' hlam hshear hf
  exact selected_tendstoUniformlyOn (u.continuousOn_operator hb) (u.source_integrable hab hG)
    (w.evolution σ p hk) (fun i => (v i).continuousOn_operator hb)
    (fun i => (v i).source_integrable hab (hG' i)) (fun i => (w' i).evolution σ p (hk' i))
    hs hs' (extendSchedule_eq σ p w hs hk)
    (fun i => extendSchedule_eq σ p (w' i) (hs' i) (hk' i)) (fun _ => rfl) hne
    (h.generator_integral hab hb) (h.source_integral hab hG hG' hg) hu hy hz

end GsqgSingular.Propagator

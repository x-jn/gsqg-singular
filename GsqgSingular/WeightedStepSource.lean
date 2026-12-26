/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.WeightedStep
public import GsqgSingular.PropagatorJetMoving

@[expose] public section

/-!
# The source controls extracted from a coefficient path

Time functions outside the prescribed interval are set to zero. All
integrals and all comparisons with norms use the closed interval.
The first-strip controls are then exactly L^78 times the two output
seminorms, including separate suprema for the vertical derivatives.
-/

noncomputable section
namespace GsqgSingular.WeightedStep

open Set Filter MeasureTheory Propagator Horizontal.VerticalJet

variable {a u L P f k r : ℝ} {V : Type*} [NormedAddCommGroup V]

def extend (x : C(Icc a 0,V)) (r : ℝ) : V :=
  if h : r ∈ Icc a 0 then x ⟨r,h⟩ else 0

theorem extend_on (x : C(Icc a 0,V)) (hr : r ∈ Icc a 0) :
    extend x r = x ⟨r,hr⟩ := dite_eq_left hr

theorem extend_continuousOn (x : C(Icc a 0,V)) :
    ContinuousOn (extend x) (Icc a 0) := by
  rw [continuousOn_iff_continuous_domRestrict]
  exact x.continuous.congr (fun r => (extend_on x r.property).symm)

theorem extend_integrable (ha : a ≤ 0) (x : C(Icc a 0,V)) :
    IntervalIntegrable (extend x) volume a 0 :=
  (extend_continuousOn x).intervalIntegrable_of_Icc ha

theorem extend_sub (x y : C(Icc a 0,V)) : extend (x-y) = extend x - extend y := by
  funext r
  by_cases h : r ∈ Icc a 0
  · rw [extend_on _ h,Pi.sub_apply,extend_on _ h,extend_on _ h]; rfl
  · simp [extend,h]

def curve {x : ℝ → V} (h : ContinuousOn x (Icc a 0)) : C(Icc a 0,V) :=
  ⟨_,continuousOn_iff_continuous_domRestrict.mp h⟩

@[simp] theorem curve_apply {x : ℝ → V} (h : ContinuousOn x (Icc a 0)) (t : Icc a 0) :
    curve h t = x t := rfl

@[simp] theorem curve_extend (x : C(Icc a 0,V)) :
    curve (extend_continuousOn x) = x := ContinuousMap.ext fun r => extend_on x r.property

variable {M : ℕ} {E : Set ℝ} [CompactSpace E]
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {ι : Jet E M →L[ℝ] H} {ρ v : ℝ → ℝ} {w : ℕ → ℝ → ℝ}
    {N : C(Icc a 0,Jet E M)}

theorem energy_path (ι : Jet E M →L[ℝ] H) (hk : 0 ≤ k)
    (ρ v : ℝ → ℝ) (N : C(Icc a 0,Jet E M)) :
    graphEnergy ι ρ v k N = vSup a ρ v M k (fun r => ι (extend N r)) := by
  have h := graphEnergy_eq ι (extend_continuousOn N) ρ v k
  change graphEnergy ι ρ v k (curve (extend_continuousOn N)) = _ at h
  rw [curve_extend, abs_of_nonneg hk] at h
  exact h

theorem jets_path (hk : 0 ≤ k) (ρ : ℝ → ℝ) (w : ℕ → ℝ → ℝ)
    (N : C(Icc a 0,Jet E M)) (j : ℕ) :
    graphJets ρ w k N j = jetSup a ρ (w j) k (horizontal M k j) (jetNorm (extend N) j) := by
  have h := pathSup_eq (extend_continuousOn N) ρ (w j) (fun t => horizontal M t j)
    (fun x => ‖component E M j x‖) k
  change graphJets ρ w k (curve (extend_continuousOn N)) j = _ at h
  rw [curve_extend, abs_of_nonneg hk] at h
  exact h

theorem energy_control (ι : Jet E M →L[ℝ] H) (hk : 0 ≤ k)
    (ht : r ∈ Icc a 0) (hρ : ContinuousOn ρ (Icc a 0))
    (hv : MonotoneOn v (Icc a 0)) (hv₀ : 0 < v a) (N : C(Icc a 0,Jet E M)) :
    0 ≤ graphEnergy ι ρ v k N ∧
    Real.exp (ρ r*k) * (1+|k|)^M * (Real.sqrt 2 * ‖ι (extend N r)‖) ≤
      graphEnergy ι ρ v k N * v r := by
  have h : Real.exp (ρ r*k) * (1+|k|)^M * (Real.sqrt 2 * ‖ι (extend N r)‖) ≤
      graphEnergy ι ρ v k N * v r := by
    rw [energy_path ι hk, ← mul_assoc, mul_assoc (Real.exp _)]
    exact le_vSup ht hv hv₀ hρ (ι.continuous.comp_continuousOn (extend_continuousOn N)) k
  have hv' := hv₀.trans_le (hv (left_mem_Icc.mpr (ht.1.trans ht.2)) ht ht.1)
  have hb : 0 ≤ graphEnergy ι ρ v k N * v r := le_trans (by positivity) h
  exact ⟨nonneg_of_mul_nonneg_left hb hv',h⟩

theorem jet_control (hk : 0 ≤ k)
    (ht : r ∈ Icc a 0) (hρ : ContinuousOn ρ (Icc a 0)) {j : ℕ}
    (hw : MonotoneOn (w j) (Icc a 0)) (hw₀ : 0 < w j a) (N : C(Icc a 0,Jet E M)) :
    0 ≤ graphJets ρ w k N j ∧
    Real.exp (ρ r*k) * horizontal M k j * jetNorm (extend N) j r ≤
      graphJets ρ w k N j * w j r := by
  have h : Real.exp (ρ r*k) * horizontal M k j * jetNorm (extend N) j r ≤
      graphJets ρ w k N j * w j r := by
    rw [jets_path hk]
    exact le_jetSup ht hw hw₀ hρ (jetNorm_continuousOn (extend_continuousOn N) j)
      (horizontal_nonneg _ _ _) (fun t _ => jetNorm_nonneg _ _ t) k
  have hw' := hw₀.trans_le (hw (left_mem_Icc.mpr (ht.1.trans ht.2)) ht ht.1)
  have hb := mul_nonneg (mul_nonneg (Real.exp_pos (ρ r*k)).le (horizontal_nonneg M k j))
    (jetNorm_nonneg (extend N) j r)
  exact ⟨nonneg_of_mul_nonneg_left (hb.trans h) hw',h⟩

theorem first_energy_source (ι : Jet E M →L[ℝ] H) (hL : 0 < L) (hk : 0 ≤ k)
    (ρ : ℝ → ℝ) (hρ : ContinuousOn ρ (Icc (-(L^40)) 0))
    (N : C(Icc (-(L^40)) 0,Jet E M)) :
    let a := L^78 * graphEnergy ι ρ (fun _ => 1/L^78) k N
    0 ≤ a ∧ ∀ᵐ r ∂volume.restrict (Icc (-(L^40)) 0),
      Real.exp (ρ r*k) * (1+|k|)^M * (Real.sqrt 2 * ‖ι (extend N r)‖) ≤ (1/L^78)^2 * a := by
  intro a
  have hc (r : ℝ) (hr : r ∈ Icc (-(L^40)) 0) :=
    energy_control (v := fun _ => 1/L^78) ι hk hr hρ (fun _ _ _ _ _ => le_rfl)
      (by positivity) N
  have ht : -(L^40) ≤ 0 := neg_nonpos.mpr (by positivity)
  refine ⟨mul_nonneg (by positivity) (hc _ (left_mem_Icc.mpr ht)).1,?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
  exact (hc r hr).2.trans_eq (by unfold a; field_simp)

theorem first_jet_source {α : ℝ} (hL : 1 ≤ L) (hk : 0 ≤ k)
    (ρ : ℝ → ℝ) (hρ : ContinuousOn ρ (Icc (-(L^40)) 0))
    (N : C(Icc (-(L^40)) 0,Jet E M)) :
    let W := firstJetWeight (jetRatio α L) (1/L^78)
    let A := fun j => L^78 * graphJets ρ W k N j
    (∀ j ≤ M, 0 ≤ A j) ∧ ∀ j ≤ M, ∀ᵐ r ∂volume.restrict (Icc (-(L^40)) 0),
      Real.exp (ρ r*k) * horizontal M k j * jetNorm (extend N) j r ≤ 1/L^78 * W j r * A j := by
  intro W A
  have hL₀ := zero_lt_one.trans_le hL
  have hc (j : ℕ) (r : ℝ) (hr : r ∈ Icc (-(L^40)) 0) :=
    jet_control (w := W) (j := j) hk hr hρ (fun _ _ _ _ _ => le_rfl)
      (firstJetWeight_pos (jetRatio_bounds hL α).1 (by positivity) _ _) N
  have ht : -(L^40) ≤ 0 := neg_nonpos.mpr (by positivity)
  refine ⟨fun j _ => mul_nonneg (by positivity) (hc j _ (left_mem_Icc.mpr ht)).1,?_⟩
  intro j _
  filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
  exact (hc j r hr).2.trans_eq (by unfold A; field_simp)

end GsqgSingular.WeightedStep

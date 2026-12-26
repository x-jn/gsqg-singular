/- Jianuo Xu, CC BY 4.0. -/
module

public import GsqgSingular.GlobalEnergyFiniteSpatial

@[expose] public section

/-!
# Time differentiation with six spatial derivatives

A classical comparison profile is required to have C⁷ slices and
a C⁶ time derivative. Joint continuity is imposed through order six
on the fundamental cell. No higher time derivatives are used.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Real ContDiff Topology
namespace GsqgSingular.GlobalEnergy.FiniteTime
open UniformDecay LocalComparison

variable {S s t : ℝ} {d : ℝ → ℝ} {e p q r : Path} {w : Word}

def trajectory (w : Word) (e : Path) : Path := fun t => jet 1 w (e t)

/-- The spatial jets of p are the time derivatives of the corresponding
jets of e. Continuity on the endpoints means one-sided continuity. -/
def ClassicalPath (S : ℝ) (e p : Path) : Prop :=
  (∀ t ∈ Icc 0 S, FinReg 7 (e t)) ∧
  (∀ t ∈ Icc 0 S, FinReg 6 (p t)) ∧
  ∀ w : Word, w.length ≤ 6 →
    ContinuousOn (Function.uncurry (trajectory w e)) (Icc 0 S ×ˢ cell) ∧
    ContinuousOn (Function.uncurry (trajectory w p)) (Icc 0 S ×ˢ cell) ∧
    ∀ t ∈ Ioo 0 S, ∀ x ∈ cell,
      HasDerivAt (fun r => trajectory w e r x) (trajectory w p t x) t

theorem ClassicalPath.sub (h : ClassicalPath S e p) (k : ClassicalPath S q r) :
    ClassicalPath S (e-q) (p-r) := by
  refine ⟨fun u hu => (h.1 u hu).sub (k.1 u hu),
    fun u hu => (h.2.1 u hu).sub (k.2.1 u hu), ?_⟩
  intro w hw
  obtain ⟨h₁,h₂,h₃⟩ := h.2.2 w hw
  obtain ⟨k₁,k₂,k₃⟩ := k.2.2 w hw
  have he (u : ℝ) (hu : u ∈ Icc 0 S) :
      trajectory w (e-q) u = trajectory w e u - trajectory w q u :=
    (h.1 u hu).sub_jet (w := w) (k.1 u hu) 1 (by omega)
  have hp (u : ℝ) (hu : u ∈ Icc 0 S) :
      trajectory w (p-r) u = trajectory w p u - trajectory w r u :=
    (h.2.1 u hu).sub_jet (w := w) (k.2.1 u hu) 1 hw
  refine ⟨(h₁.sub k₁).congr (fun z hz => congrFun (he _ hz.1) z.2),
    (h₂.sub k₂).congr (fun z hz => congrFun (hp _ hz.1) z.2), ?_⟩
  intro u hu x hx
  rw [hp u (Ioo_subset_Icc_self hu)]
  exact ((h₃ u hu x hx).sub (k₃ u hu x hx)).congr_of_eventuallyEq
    (Eventually.mono (Icc_mem_nhds hu.1 hu.2) fun _ h' => congrFun (he _ h') x)

theorem ClassicalPath.of_regular (he : Regular S e) : ClassicalPath S e (time S e) := by
  refine ⟨fun _ ht => FinReg.of_smooth (he.slice ht) _,
    fun _ ht => FinReg.of_smooth (he.time_reg.slice ht) _, ?_⟩
  intro w _
  have hr := path_reg he 1 w
  refine ⟨hr.smooth.continuousOn.mono (prod_mono_right (subset_univ _)),
    (path_reg he.time_reg 1 w).smooth.continuousOn.mono
      (prod_mono_right (subset_univ _)), ?_⟩
  intro u hu x _
  have h := (hr.time_deriv (Ioo_subset_Icc_self hu) x).hasDerivAt (Icc_mem_nhds hu.1 hu.2)
  rw [time_jet he hu] at h
  exact h

theorem mass_jet_deriv (he : ClassicalPath S e p) (ht : t ∈ Ioo 0 S) (hw : w.length ≤ 6) :
    HasDerivAt (fun r => mass (jet 1 w (e r)))
      (2 * pair (jet 1 w (e t)) (jet 1 w (p t))) t := by
  obtain ⟨hc,hd,h⟩ := he.2.2 w hw
  unfold pair
  rw [← integral_const_mul]
  refine EnergyUnique.deriv_integral (F := fun r x => trajectory w e r x ^ 2)
    (D := fun r x => 2 * (trajectory w e r x * trajectory w p r x))
    (hc.pow 2) (continuousOn_const.mul (hc.mul hd)) ?_ ht
  intro u hu x hx
  exact ((h u hu x hx).pow 2).congr_deriv (by simp [mul_assoc])


theorem piece_deriv (he : ClassicalPath S e p) (ht : t ∈ Ioo 0 S)
    (hd : HasDerivAt d s t) (hp : 0 < d t) (hw : w.length ≤ 6) :
    HasDerivAt (fun r => piece (d r) (e r) w)
      (2 * pair (jet (d t) w (e t)) (jet (d t) w (p t)) / d t ^ 2 +
        2 * ((w.length : ℝ) - 1) * (s / d t) * piece (d t) (e t) w) t := by
  have ht' := Ioo_subset_Icc_self ht
  have hw' : w.length ≤ 7 := by omega
  have h₁ := mass_jet_deriv he ht hw
  have h₂ := power_deriv hd hp w.length
  have h₃ := (((h₂.pow 2).mul h₁).div (hd.pow 2) (sq_pos_of_pos hp).ne')
  have hq : ∀ᶠ r in 𝓝 t, piece (d r) (e r) w =
      ((d r ^ w.length) ^ 2 * mass (jet 1 w (e r))) / d r ^ 2 := by
    filter_upwards [Icc_mem_nhds ht.1 ht.2] with r hr
    rw [piece, (he.1 r hr).scale _ hw', mass_smul]
  apply (h₃.congr_of_eventuallyEq hq).congr_deriv
  rw [piece, (he.1 _ ht').scale (d t) hw', (he.2.1 _ ht').scale (d t) hw,
    pair_bismul, mass_smul]
  norm_num
  field_simp
  ring

theorem piece_continuous (he : ClassicalPath S e p) (hd : ContinuousOn d (Icc 0 S))
    (hp : ∀ r ∈ Icc 0 S, 0 < d r) (hw : w.length ≤ 6) :
    ContinuousOn (fun r => piece (d r) (e r) w) (Icc 0 S) := by
  have hmc : ContinuousOn (fun r => mass (jet 1 w (e r))) (Icc 0 S) :=
    EnergyUnique.continuous_integral (F := fun t x => trajectory w e t x ^ 2)
      ((he.2.2 w hw).1.pow 2)
  apply ((((hd.pow w.length).pow 2).mul hmc).div
    (hd.pow 2) (fun r hr => (sq_pos_of_pos (hp r hr)).ne')).congr
  intro r hr
  change piece (d r) (e r) w = (d r ^ w.length)^2 * mass (jet 1 w (e r)) / d r^2
  rw [piece, (he.1 _ hr).scale (w := w) _ (by omega), mass_smul]

theorem energy_continuous (he : ClassicalPath S e p) (hd : ContinuousOn d (Icc 0 S))
    (hp : ∀ r ∈ Icc 0 S, 0 < d r) :
    ContinuousOn (fun r => energy (d r) (e r)) (Icc 0 S) := by
  simp_rw [energy_eq]
  exact continuousOn_finsetSum _ (fun _ hw => piece_continuous he hd hp (indices_length hw))

theorem energy_slope (he : ClassicalPath S e p) (ht : t ∈ Ioo 0 S)
    (hd : HasDerivAt d s t) (hp : 0 < d t) :
    ∃ D, HasDerivAt (fun r => energy (d r) (e r)) D t ∧
      D ≤ 2 * ((∑ w ∈ indices 6, pair (jet (d t) w (e t))
        (jet (d t) w (p t))) / d t ^ 2) +
      10 * |s / d t| * energy (d t) (e t) := by
  simp_rw [energy_eq]
  refine ⟨_, HasDerivAt.fun_sum (u := indices 6) (A := fun w r => piece (d r) (e r) w)
    (fun _ hw => piece_deriv he ht hd hp (indices_length hw)), ?_⟩
  rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.mul_sum, mul_div_assoc,
    Finset.mul_sum]
  apply add_le_add le_rfl
  apply Finset.sum_le_sum
  intro w hw
  have hw' : (w.length:ℝ) ≤ 6 := by exact_mod_cast indices_length hw
  have h₁ : |2 * ((w.length : ℝ) - 1)| ≤ 10 := by
    have h₂ : 0 ≤ (w.length:ℝ) := Nat.cast_nonneg _
    rw [abs_le]
    constructor <;> linarith
  apply mul_le_mul_of_nonneg_right _ (div_nonneg (mass_nonneg _) (sq_nonneg _))
  apply (le_abs_self _).trans
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right h₁ (abs_nonneg _)

end GsqgSingular.GlobalEnergy.FiniteTime

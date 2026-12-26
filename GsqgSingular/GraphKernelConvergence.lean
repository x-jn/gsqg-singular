/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.GraphKernelLinear
public import GsqgSingular.GraphKernelMixed
public import GsqgSingular.GraphKernelConcrete

@[expose] public section

/-!
# Physical cutoff errors in total order

Only the first jet must be small. The decay with the truncation length
is uniform in the horizontal position and the vertical label, even
after taking the full allocation of the available derivatives.
-/

noncomputable section
open MeasureTheory Filter Set
namespace GsqgSingular.GraphKernel
open Horizontal Horizontal.VerticalJet

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  {m h : ℕ} {ε ω R t : ℝ} {μ : Measure ℝ} {u : ℝ → Jet (domain ε) m}
  {r : Fin (m+1)}

theorem tailMass_nonneg {α : ℝ} (ha : 1 < α) (hR : 0 < R) : 0 ≤ tailMass α R := by
  have hα := sub_pos.mpr ha
  unfold tailMass
  positivity

theorem Tuple.tame_cutoff (T : Tuple ι m) (ht : 1 ≤ t) (hR : 0 < R)
    (hsame : ∀ r, |r| ≤ R → T.χ r = 1) (hχ : ∀ r, T.χ r ∈ Icc (0:ℝ) 1) :
    A T.ω (∑ i, T.k i) (T.output - T.full.output) ≤ (m+1 : ℝ) * (Fintype.card ι + 1 : ℝ)^m *
      (T.c * T.Q * 8^Fintype.card ι * (t^m * ∏ i, T.budget t i) *
        (6 * tailMass T.α R)) := by
  have hQ := T.profile.nonneg
  have hc := T.hc
  have hp := T.budget_prod_nonneg ht
  have hi := tailMass_nonneg T.ha hR
  unfold Tuple.full
  refine T.total_difference (by positivity) ?_
  intro r j hj i hfree hrest y
  have hsum := mem_distributions.mp hj
  have hj' := hsum.trans_le (Nat.le_of_lt_succ r.isLt)
  refine (mode_cutoff_error T.ha T.hb T.hc T.cutoff hχ hR hsame
    (T.weight.profile ((degree_le j none).trans hj'))
    (T.charged_inputs ht i j hfree hrest) y.property).trans ?_
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (T.charge_prod ht i j (by omega)) (by positivity)) (by positivity)

abbrev untruncated (D : KernelData ε m) : KernelData ε m :=
  {D with χ := fun _ => 1, cutoff := measurable_const, bound := by simp}

theorem mixedMode_sub_bound (D : KernelData ε m) (hω : 0 ≤ ω) (u : ℝ → Jet (domain ε) m)
    (hr : h ≤ m-r.val) (n : ℕ) (X : ℝ) (k : Fin (n+1) → ℝ) :
    ‖mixedMode D hω u r h n X k - mixedMode (untruncated D) hω u r h n X k‖ ≤
      A ω (∑ i, k i) (D.result hω k (fun i => u (k i)) -
        (untruncated D).result hω k (fun i => u (k i))) := by
  unfold mixedMode jetFrequency
  rw [← smul_sub, ← map_sub, ← smul_sub, map_smul]
  simp only [norm_smul, norm_pow, norm_mul, Complex.norm_I, norm_phase, one_mul,
    mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hω]
  refine le_trans ?_ (coord_le_A hω _ _ r)
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  have hp : |∑ i, k i| * ω ≤ P ω (∑ i, k i) := by
    rw [mul_comm]
    exact le_add_of_nonneg_left zero_le_one
  exact (pow_le_pow_left₀ (by positivity) hp h).trans (pow_le_pow_right₀ (one_le_P hω _) hr)

def cutoffCoefficient (μ : Measure ℝ) (D : KernelData ε m)
    (t ω : ℝ) (u : ℝ → Jet (domain ε) m) (n : ℕ) :=
  ((m+1:ℝ)*D.c*D.Q*t^m) * ((↑(n+1) : ℝ)+1)^m *
    (8 * ∫ k, reserve D.order (fun _ => 1) t ω u k ∂μ)^(n+1)

variable [SigmaFinite μ]

theorem mixedTerm_cutoff (D : KernelData ε m) (hω : 0 ≤ ω)
    (hu : Data μ ω u) (ht : 1 ≤ t) (hR : 0 < R) (hsame : ∀ r, |r| ≤ R → D.χ r = 1)
    (hχ : ∀ r, D.χ r ∈ Icc (0:ℝ) 1) (hr : h ≤ m-r.val) (n : ℕ) (X : ℝ) :
    ‖mixedTerm μ D hω u r h n X - mixedTerm μ (untruncated D) hω u r h n X‖ ≤
      cutoffCoefficient μ D t ω u n * (6 * tailMass D.α R) := by
  let ι := Fin (n+1)
  let C := (m+1:ℝ)*((↑(n+1) : ℝ)+1)^m*D.c*D.Q*8^(n+1)*t^m*(6*tailMass D.α R)
  let v := fun _ : ι => reserve D.order (fun _ => 1) t ω u
  let g := fun k : ι → ℝ => ∏ i, v i (k i)
  have hg : Integrable g (frequencies ι μ) :=
    Integrable.fintype_prod (fun _ => (hu.unitWeight.reserve_integral hω D.order t).1)
  have hi (D : KernelData ε m) := mixedMode_integrable D hω hu hr n X
    (outputCost_integral (ι := ι) D hω hu.unitWeight ht).1
  unfold mixedTerm
  rw [← integral_sub (hi _) (hi _)]
  refine (norm_integral_le_of_norm_le (hg.const_mul C) (Eventually.of_forall ?_)).trans_eq ?_
  · intro k
    refine (mixedMode_sub_bound D hω u hr n X k).trans ?_
    have hh := (D.tuple hω k (fun i => u (k i))).tame_cutoff ht hR hsame hχ
    refine hh.trans_eq ?_
    simp only [KernelData.tuple, Tuple.budget, C, g, v, reserve, one_mul, ι, Fintype.card_fin]
    ring
  rw [integral_const_mul, show (∫ k, g k ∂frequencies ι μ) = ∏ i, ∫ s, v i s ∂μ from
    integral_fintype_prod_eq_prod (E := fun _ => ℝ) (μ := fun _ => μ) v]
  unfold cutoffCoefficient v C
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_pow]
  ring

theorem mixedTerm_summable (D : KernelData ε m) (hω : 0 ≤ ω)
    (hu : Data μ ω u) (hs : mass μ ω (fun k => firstJet D.order (u k)) < 1/8)
    (hr : h ≤ m-r.val) (X : ℝ) : Summable (fun n => mixedTerm μ D hω u r h n X) := by
  obtain ⟨hi,hg⟩ := all_orders_summable D hω hu.unitWeight
    (by simpa only [weightedMass, mass, one_mul] using hs)
  exact Summable.of_norm_bounded hg (fun n => mixedTerm_bound D hω u hr n X (hi n))

theorem mixedSeries_cutoff (D : KernelData ε m) (hω : 0 ≤ ω)
    (hu : Data μ ω u) (hs : mass μ ω (fun k => firstJet D.order (u k)) < 1/8)
    (ht : 1 ≤ t) (hg : Summable (cutoffCoefficient μ D t ω u))
    (hR : 0 < R) (hsame : ∀ r, |r| ≤ R → D.χ r = 1)
    (hχ : ∀ r, D.χ r ∈ Icc (0:ℝ) 1) (hr : h ≤ m-r.val) (X : ℝ) :
    ‖mixedSeries μ D hω u r h X - mixedSeries μ (untruncated D) hω u r h X‖ ≤
      (∑' n, cutoffCoefficient μ D t ω u n) * (6 * tailMass D.α R) := by
  have h₁ := mixedTerm_summable D hω hu hs hr X
  have h₂ := mixedTerm_summable (untruncated D) hω hu hs hr X
  exact (h₁.hasSum.sub h₂.hasSum).norm_le_of_bounded (hg.hasSum.mul_right _)
    (fun n => mixedTerm_cutoff D hω hu ht hR hsame hχ hr n X)

omit [SigmaFinite μ] in
theorem cutoffCoefficient_summable (D : KernelData ε m) (hω : 0 ≤ ω)
    (hu : Data μ ω u) (hs : mass μ ω (fun k => firstJet D.order (u k)) < 1/8) :
    ∃ t : ℝ, 1 ≤ t ∧ Summable (cutoffCoefficient μ D t ω u) := by
  obtain ⟨t,ht,hsmall⟩ := hu.unitWeight.reserve_small hω D.order
    (by simpa only [weightedMass,mass,one_mul] using hs)
  have hh : 0 ≤ 8 * ∫ k, reserve D.order (fun _ => 1) t ω u k ∂μ :=
    mul_nonneg (by norm_num) (integral_nonneg fun k => mul_nonneg zero_le_one
      (tameCost_nonneg D.order ht hω _ _))
  have hQ := (D.weight.profile (Nat.zero_le m)).nonneg
  have hc := D.hc
  have hg := Series.summable_majorant m ((m+1:ℝ)*D.c*D.Q*t^m) (by positivity) hh hsmall
  exact ⟨t,ht,(summable_nat_add_iff 1).mpr hg⟩

/-- The literal derivative obtained by first taking r vertical derivatives,
then h derivatives in the physical horizontal coordinate X. -/
def mixedDerivative (ε ω : ℝ) (K : ℝ → ℝ → ℝ) (p : ℝ → ℝ) (f : Field)
    (r h : ℕ) (X y : ℝ) : ℂ :=
  iteratedDeriv h (fun s => iteratedDerivWithin r
    (fun t => (graphDifference K ω p f (ω*s) t:ℂ)) (domain ε) y) X

/-- Decay of the finite truncation in all the available mixed derivatives.
Both the choice of the smooth window and its length are made after B. -/
theorem signed_cutoff {α : ℝ} {φ : ℝ → ℝ} {f : Field}
    (ha : 1 < α) (hb : α < 2) (hφ : Band.Bump ε φ)
    (h₀ : 0 < ε) (hε : ε ≤ 1/10) (hm : 0 < m) (hu : Data μ ω u) (hω : 0 ≤ ω)
    (hs : mass μ ω (fun k => firstJet hm (u k)) ≤ 1/32)
    (hf : Measurable f) (hrep : Represents μ u f) :
    let p := GraphLevel.signedDensity φ
    let c := greenConstant α
    ∃ B : ℝ, 0 ≤ B ∧ ∀ ρ : ℝ → ℝ, Window ρ → ∀ d : ℝ, 8 ≤ d →
      ∀ j : Fin (m+1), ∀ h ≤ m-j.val, ∀ X : ℝ, ∀ y : domain ε,
      ‖mixedDerivative ε ω (cutoff ρ d α c) p f j.val h X y -
       mixedDerivative ε ω (potential α c) p f j.val h X y‖ ≤ B * d^(-(α-1)) := by
  intro p c
  obtain ⟨Q,hq⟩ := signed_profileJet hφ m
  let F : KernelData ε m :=
    ⟨α,c,Q,fun _ => 1,fun y => (p y:ℂ),ha,hb,(greenConstant_pos ha hb).le,
      h₀,hε,hm,measurable_const,by simp,hq⟩
  have hs' : mass μ ω (fun k => firstJet hm (u k)) < 1/8 := by linarith
  obtain ⟨t,ht,hg⟩ := cutoffCoefficient_summable F hω hu hs'
  let S := ∑' n, cutoffCoefficient μ F t ω u n
  have hα := sub_pos.mpr ha
  refine ⟨|S| * (12*(1+1/(α-1))*2^(α-1)), by positivity, ?_⟩
  intro ρ hρ d hd j h hj X y
  have hd' : 0 < d := by linarith
  let D : KernelData ε m :=
    { F with
      χ := fun r => ρ (r/d)
      cutoff := hρ.smooth.continuous.measurable.comp (measurable_id.div_const d)
      bound := fun _ => hρ.bound _ }
  have hc := graph_mixed D (p := p) rfl (agrees_cutoff α c hρ.one hd) hu hω hs hf hrep j
  have hu' := graph_mixed (untruncated D) (p := p) rfl (agrees_full α c) hu hω hs hf hrep j
  unfold mixedDerivative
  rw [hc.2.2 h hj X y,hu'.2.2 h hj X y,← sub_apply]
  refine (ContinuousMap.norm_coe_le_norm _ y).trans ?_
  have hm' := mixedSeries_cutoff D hω hu hs' ht hg (half_pos hd') (hρ.scaled_one hd')
    (fun _ => hρ.range _) hj X
  refine hm'.trans ?_
  change S * (6 * tailMass α (d/2)) ≤ _
  refine (mul_le_mul_of_nonneg_right (le_abs_self _) (mul_nonneg (by norm_num)
    (tailMass_nonneg ha (half_pos hd')))).trans_eq ?_
  rw [tailMass, Real.div_rpow hd'.le (by norm_num), show 1-α = -(α-1) by ring,
    Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2), div_inv_eq_mul]
  ring

end GsqgSingular.GraphKernel

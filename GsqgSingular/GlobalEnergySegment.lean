/- Jianuo Xu, CC BY 4.0. -/
module

public import GsqgSingular.GlobalEnergyProtected

@[expose] public section

/-!
# Inputs for an arbitrary time subdivision of one characteristic flow

All pieces use the original labels at time zero. Only the clock is
translated. Thus a comparison profile may change its time derivative
without needing a new decomposition of the true solution.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Real ContDiff Topology
namespace GsqgSingular.GlobalEnergy
open Scales UniformDecay FourierDeriv

variable {α S T τ t : ℝ} {q : Path}

def shifted (τ : ℝ) (q : Path) : Path := fun s => q (s+τ)

theorem shift_mem (hτ : 0 ≤ τ) (hs : T+τ ≤ S) :
    MapsTo (fun s => s+τ) (Icc 0 T) (Icc 0 S) :=
  fun _ h => ⟨add_nonneg h.1 hτ,(add_le_add h.2 le_rfl).trans hs⟩

theorem shift_regular (h : Regular S q) (hT : 0 < T) (hτ : 0 ≤ τ) (hs : T+τ ≤ S) :
    Regular T (shifted τ q) := by
  let F : ℝ × Point → ℝ × Point := fun p => (p.1 + τ,p.2)
  have hd : ContDiff ℝ ∞ F := (contDiff_fst.add contDiff_const).prodMk contDiff_snd
  have hm : MapsTo F (Icc 0 T ×ˢ (univ : Set Point)) (Icc 0 S ×ˢ (univ : Set Point)) :=
    fun _ hp => ⟨shift_mem hτ hs hp.1,hp.2⟩
  exact ⟨hT,h.smooth.comp hd.contDiffOn hm,fun _ ht => h.periodic _ (shift_mem hτ hs ht)⟩

theorem shift_time (h : Regular S q) (hT : 0 < T) (hτ : 0 ≤ τ) (hs : T+τ ≤ S)
    (ht : t ∈ Icc 0 T) :
    time T (shifted τ q) t = time S q (t+τ) := by
  funext x
  have hh := h.time_deriv (shift_mem hτ hs ht) x
  have hr : HasDerivWithinAt (fun r => r+τ) 1 (Icc 0 T) t :=
    ((hasDerivAt_id' t).add_const τ).hasDerivWithinAt
  exact ((hh.comp t hr (shift_mem hτ hs)).congr_deriv (mul_one _)).derivWithin
    (uniqueDiffOn_Icc hT t ht)

/-- At a point in any translated piece, the true equation, the
support-restricted coefficient estimate, and the model velocity follow
from the geometric hypotheses. The constant is chosen before the
number of pieces, the number of older layers and all strip widths. -/
theorem segment_inputs (hα : 1 < α) (hu : α < 2) :
    ∃ C : ℝ, 0 < C ∧
    ∀ {S T τ t z b c L : ℝ} {j : ℕ} {F : ℕ → Field} {a d : ℕ → ℝ}
      {f g G : Field} {θ : Path} {u : Velocity} {O : Cut.Rotation} {U : ℕ → Set Point}
      (h : Solves α f S θ u),
      let I := Finset.range (j+1)
      let q := shifted τ (TorusFlow.passive (TorusFlow.of_solves h) g)
      let A := fun k => TorusFlow.passive (TorusFlow.of_solves h) (F k) (t+τ)
      let X := Synthesis.velocity α (∑ k ∈ I, A k)
      let χ := PV.Convolution.mask L O
      SmoothPeriodic g → (∀ k ∈ I, SmoothPeriodic (F k)) →
      (∀ x, f x = ((∑ k ∈ I, F k x) + a j * g x) - z) →
      0 < T → 0 ≤ τ → T+τ ≤ S → t ∈ Icc 0 T → 40 ≤ b → C ≤ c →
      0 < L → (∀ y, PV.radius (O y) = PV.radius y) →
      (∀ k ≤ j, 0 < d k) → (∀ k < j, d j ≤ d k / 4) →
      (∀ k ≤ j, factor α (a k) (d k) ≤ 4 * H b k) →
      (∀ k < j, ∀ x, |F k x| ≤ a k) → (∀ x, |F j x| ≤ 2 * a j) →
      (∀ k < j, EqOn (A k) (fun _ => a k) (U k)) →
      (∀ k < j, ∀ x ∈ tsupport (q t) ∪ tsupport G,
        ∀ y ∉ U k, d k / 10 ≤ PV.radius (y-x)) →
      IsOpen (U j) → EqOn (q t) G (U j) →
      (∀ x ∉ U j, ∀ y ∈ tsupport (A j), d j / 4 ≤ PV.radius (y-x)) →
      Regular T q ∧ Cut.Valid Cut.shape χ ∧
      (ContDiff ℝ ∞ X ∧ Periodic X ∧ divergence X = 0) ∧
      (∀ i, Margin (d j) (exterior (d j) X i) (q t - G) (c * H b j)) ∧
      (∀ x, time T q t x + fderiv ℝ (q t) x (active α (a j) X (q t) x) = 0) ∧
      Cut.modelVelocity α (a j) X χ (q t) G =
        u (t+τ) - a j • PV.Convolution.squareVelocity α L O (q t) +
          a j • PV.Convolution.squareVelocity α L O G := by
  obtain ⟨C,hC,hmargin⟩ := margin_of_plateaux (ι := ℕ) hα hu
  refine ⟨128*C,by positivity,?_⟩
  intro S T τ t z b c L j F a d f g G θ u O U h I q A X χ hreg hF hdata hT hτ hs ht
    hb hc hL hO hd hsep hν ho hy hp hdist hU he hys
  have ht' : t+τ ∈ Icc 0 S := shift_mem hτ hs ht
  have hq := TorusFlow.passive_regular (TorusFlow.of_solves h) h.velocitySmooth hreg
  have hA (k) (hk : k ∈ I) : SmoothPeriodic (A k) :=
    (TorusFlow.passive_regular (TorusFlow.of_solves h) h.velocitySmooth (hF k hk)).slice ht'
  have hj : j ∈ I := Finset.mem_range.mpr (Nat.lt_succ_self _)
  obtain ⟨hρ,hμ,hamp,hsum,hplateau⟩ := exterior_inputs hu.le hb hC.le hc hd hsep hν ho
    hy hp hdist hU he (hA j hj).1.continuous hys
  obtain ⟨hv,hm⟩ := hmargin (hd j le_rfl) I A (exteriorRadius j d) (fun k => 64 * H b k)
    (q t-G) hA hρ hμ
    (fun k hk x => hamp k hk (TorusFlow.back (TorusFlow.of_solves h) (t+τ) x)) hplateau
  have hsplit : active α (a j) X (q t) = u (t+τ) := active_split hu.le h hreg hF hdata ht'
  refine ⟨shift_regular hq hT hτ hs,Cut.valid_square hL hO,hv,?_,?_,
    square_replacement hsplit⟩
  · intro i w hw hn x hx
    exact (hm i w hw hn x hx).trans hsum
  · intro x
    rw [hsplit]
    unfold q
    rw [shift_time hq hT hτ hs ht]
    exact passive_equation h hreg ht' x

/-- On each individual closed piece, continuity of the physical jets
through six gives the required integrability. Distinct endpoint values
on different pieces are allowed. -/
theorem residual_integrable {r : Path} {d : ℝ → ℝ}
    (hc : ∀ w : Word, w.length ≤ 6 →
      ContinuousOn (Function.uncurry (FiniteTime.trajectory w r)) (Icc 0 S ×ˢ cell))
    (hr : ∀ t ∈ Icc 0 S, FinReg 6 (r t))
    (hd : ContinuousOn d (Icc 0 S)) (hδ : ∀ t ∈ Icc 0 S, 0 < d t) :
    IntegrableOn (fun t => size (d t) (r t)) (Icc 0 S) := by
  have h (w : Word) (hw : w.length ≤ 6) :
      ContinuousOn (fun s => piece (d s) (r s) w) (Icc 0 S) := by
    have hmc : ContinuousOn (fun s => LocalComparison.mass (jet 1 w (r s))) (Icc 0 S) :=
      EnergyUnique.continuous_integral (F := fun t x => FiniteTime.trajectory w r t x ^ 2)
        ((hc w hw).pow 2)
    apply ((((hd.pow w.length).pow 2).mul hmc).div
      (hd.pow 2) (fun s hs => (sq_pos_of_pos (hδ s hs)).ne')).congr
    intro s hs
    change piece (d s) (r s) w =
      (d s ^ w.length)^2 * LocalComparison.mass (jet 1 w (r s)) / d s^2
    rw [piece, (hr _ hs).scale (w := w) _ hw, mass_smul]
  have he : ContinuousOn (fun s => energy (d s) (r s)) (Icc 0 S) := by
    simp_rw [energy_eq]
    exact continuousOn_finsetSum _ (fun _ hw => h _ (indices_length hw))
  exact he.sqrt.integrableOn_Icc

namespace Cut

theorem compact_smul (α a : ℝ) (χ f : Field) :
    compact α χ (a • f) = a • compact α χ f := by
  funext x
  have he (i : Bool) : law α 1 χ i (a • f) x = a * law α 1 χ i f x := by
    unfold law PV.Convolution.action
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with z
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  apply Prod.ext
  · change 1 * law α 1 χ false (a • f) x = a * (1 * law α 1 χ false f x)
    rw [he, one_mul, one_mul]
  · change 1 * law α 1 χ true (a • f) x = a * (1 * law α 1 χ true f x)
    rw [he, one_mul, one_mul]

theorem compact_add {χ f g : Field} {B : ℝ}
    (ha : 1 < α) (hu : α < 2) (hc : Valid B χ)
    (hf : SmoothPeriodic f) (hg : SmoothPeriodic g) :
    compact α χ (f+g) = compact α χ f + compact α χ g := by
  have h := compact_sub ha hu hc (add_reg hf hg) hg
  rw [add_sub_cancel_right] at h
  exact (eq_sub_iff_add_eq.mp h).symm

/-- The residual velocity written with the actual exterior in gb:gres
is exactly the one used for gc:model. All terms containing the
aggregated younger scalar cancel or recombine with the full velocity. -/
theorem glue_velocity {L : ℝ} {O : Rotation} {q Y : Field}
    (ha : 1 < α) (hu : α < 2) (hL : 0 < L)
    (hO : ∀ z, PV.radius (O z) = PV.radius z)
    (hq : SmoothPeriodic q) (hY : SmoothPeriodic Y) (a : ℝ) (X : VectorField) (G : Field) :
    modelVelocity α a (X + Synthesis.velocity α Y) (PV.Convolution.mask L O) q G =
      X + PV.Convolution.exteriorVelocity α L O (a • q + Y) +
        a • PV.Convolution.squareVelocity α L O G +
        PV.Convolution.squareVelocity α L O Y := by
  have hq' := smul_reg hq a
  rw [modelVelocity, PV.Convolution.exteriorVelocity_eq ha hu hL hO (add_reg hq' hY),
    ← compact_square, ← compact_square, ← compact_square, velocity_sum_two hu.le hq' hY,
    velocity_smul hu.le hq a, compact_add ha hu (valid_square hL hO) hq' hY,
    compact_smul, smul_sub]
  abel

end Cut

end GsqgSingular.GlobalEnergy

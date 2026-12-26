/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.BareGlueCore
public import GsqgSingular.BareGlueSlow
public import GsqgSingular.BareTangentCentralInputs
public import GsqgSingular.BareTangentDivision
public import GsqgSingular.PacketBudgetLattice

@[expose] public section

/-!
# Recovering the interior jets on a matched physical prefix
-/

noncomputable section
open Set Real Filter
open scoped ContDiff Topology
namespace GsqgSingular.BareGlue
open Scales FrameChain LayerScale Causal.Observed
open EarlyProfile (Transport affine background)
open BareTangent (barePath recoveredEstimate)
open EarlyEnergy (Cb)
open UniformDecay (time)
open RecoveryEnergy (Matched Plateaus stretch span outerVelocity)

variable {α b first e B c C c' C' S K : ℝ} {φ : ℝ → ℝ} {m n i : ℕ}
    {Ω : ℕ → Schauder.Window} {z : TrialUpdate.Trials Ω α b first c C} {y : ℕ → Stage b}
    {ha : 1 < α} {hu : α < 2} {hi : i ≤ n} {h₀ : 0 < S} {hS : S ≤ T b}
    {Wb : Path} {O : Velocity}

theorem matched_clock (hf : 0 < first) (hm : Matched n z y) (hj : i+1 ≤ n)
    {t : ℝ} (ht : t ∈ Icc 0 (T b)) :
    GlobalEnergy.factor α (Schauder.amplitude z (i+1)) (span y first t (i+1)) =
      (y i).speed α i t := by
  rw [hm _ hj,GlobalEnergy.factor,span,LayerScale.clock (g := lengths y) (i := i+1) α hf
    (fun j _ => (y j).F.positive _ (right_mem_Icc.mpr (T_pos b).le))
    (fun j _ => (y j).F.positive _ ht)]
  rfl

def old_strip (α b : ℝ) (i m : ℕ) (V O : Point → Point) : Prop :=
  ∀ x : Point, |x.1| ≤ PacketBudget.boxSize α (L b i) →
    80/100 ≤ |x.2| ∧ |x.2| ≤ 120/100 →
    ‖V x - O x‖ ≤ exp (-50000 * Q b (i+1)^m)

theorem middle_in_strip {x : Point} (h : ‖x‖ ≤ middle (frameRadius α b i) (Q b (i+1))) :
    |x.1| ≤ PacketBudget.boxSize α (L b i) := by
  rw [PacketBudget.boxSize,PacketBudget.q_scales,
    show (1000:ℝ) = ((1000:ℕ):ℝ) by norm_num,Real.rpow_natCast]
  have h₁ : |x.1| ≤ ‖x‖ := norm_fst_le x
  exact (h₁.trans h).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (one_le_Q _ _) (by decide)) (StripTimes.width_pos _ _).le)

def reference (α b : ℝ) (i : ℕ) (y : Stage b) (Wb : Path) (O : Velocity) :=
  affine (TimeChange.longitudinal y.F) (TimeChange.transverse y.F) +
    background α (cutoff α b i) (y.speed α i) Wb O

theorem reference_track (ha : 1 < α) (hu : α < 2) (ht : 0 < S) (hs : S ≤ T b)
    {v : Stage b} (hM : ContinuousOn v.M (Icc 0 S))
    (hO : EarlyProfile.Spatial (T b) 6 O) (hW : EarlyProfile.Spatial (T b) 7 Wb)
    (htr : Transport (T b) (reference α b i v Wb O) Wb) :
    Track S 6 Wb (time S Wb) := by
  have he : ContinuousOn v.F.e (Icc 0 S) :=
    (HasDerivWithinAt.continuousOn v.F.de).mono (Icc_subset_Icc_right hs)
  have hg : ContinuousOn v.F.g (Icc 0 S) :=
    (HasDerivWithinAt.continuousOn v.F.dg).mono (Icc_subset_Icc_right hs)
  have hj := MovingFrame.J.continuous.comp_continuousOn he
  have hv := hM.clm_apply hj
  have hu' := hM.clm_apply he
  have hχ : ContinuousOn (TimeChange.longitudinal v.F) (Icc 0 S) :=
    (he.fst.mul hu'.fst).add (he.snd.mul hu'.snd)
  have hβ : ContinuousOn (TimeChange.transverse v.F) (Icc 0 S) :=
    ((he.fst.mul hv.fst).add (he.snd.mul hv.snd)).add
      ((hj.fst.mul hu'.fst).add (hj.snd.mul hu'.snd))
  have hν : ContinuousOn (v.speed α i) (Icc 0 S) :=
    continuousOn_const.mul ((hg.div_const _).rpow_const
      fun _ _ => Or.inr (zero_le_one.trans ha.le))
  have hsub : Icc 0 S ⊆ Icc 0 (T b) := Icc_subset_Icc_right hs
  exact slow_track ha hu (PacketBudget.radius_pos _ _ _) hχ hβ hν (spatial_restrict hO hs)
    (spatial_restrict hW hs) (fun _ ht' x => (htr _ (hsub ht') x).mono hsub) ht le_rfl

theorem jets_lower {D L : ℝ} {f : Field} (hD : 0 ≤ D) (hL : 0 ≤ L)
    (h : JetBound (4*D) 12 f (exp (-15000*L))) :
    JetBound (3*D) 7 f (exp (-400*L)) :=
  (h.lower (by decide : 7 ≤ 12) (by linarith : 3*D ≤ 4*D)).mono (exp_le_exp.mpr (by linarith))

set_option maxHeartbeats 1000000 in
theorem eventually_central (ha : 1 < α) (hu : α < 2) (hc : 0 < c)
    (hφ : Band.Bump e φ) (he : e ≤ 1/10) (hm : 8 ≤ m) (C C' floor : ℝ) :
    ∀ᶠ b : ℝ in atTop, ∀ {Ω : ℕ → Schauder.Window} {first B S τ c' : ℝ} {n i : ℕ}
      {z : TrialUpdate.Trials Ω α b first c C} {y : ℕ → Stage b}
      {hi : i ≤ n} {h₀ : 0 < S} {hS : S ≤ T b} {Wb : Path} {O : Velocity},
      recoveredEstimate ha hu φ m B n z y hi h₀ hS →
      0 < first → first ≤ 1 → L b 0 ^ (-floor) ≤ first ^ α →
      Growth b c' C' n (lengths y) → Matched n z y → Plateaus ha hu B S n z y →
      i+1 ≤ n → (y i).admissible c C τ i →
      EqOn (y i).M (matrix ha hu.le B (T_pos b) n z i) (Icc 0 S) →
      Track S 6 Wb (time S Wb) →
      Transport (T b) (reference α b i (y i) Wb O) Wb →
      Wb 0 = (fun x => Band.b φ x.2) →
      (∀ t ∈ Icc 0 S, Cb 40 (Wb t) (Q b (i+1))) →
      (∀ t ∈ Icc 0 S, ∀ x, |x.2| ≤ 85/100 → Wb t x = 1) →
      (∀ t ∈ Icc 0 S, ∀ x, 114/100 ≤ |x.2| → Wb t x = 0) →

      (∀ t ∈ Icc 0 S, old_strip α b i m
        ((y i).F.residual (w b i) (outerVelocity ha hu B n z y i) t) (O t)) →
      ∀ t ∈ Icc 0 S,
        JetBound (4*frameRadius α b i) 12
          ((barePath ha hu φ m B n z y hi h₀ hS t ∘ (y i).F.A (w b i) t)-Wb t)
          (exp (-15000 * Q b (i+1)^m)) := by
  filter_upwards [eventually_size ha hu hm,
    BareTangent.eventually_interior ha hu hφ he,
    BareTangent.eventually_central_inputs ha hu hc C C' floor,
    BareTangent.eventually_central_solenoidal ha hu hc C floor]
    with b hsize hinit hinputs hsol
  intro Ω first B S τ c' n i z y hi h₀ hS Wb O
    h hf hf' hfloor hg heq hp hj had hM hWb htr hzero hreg hone hflat hv
  obtain ⟨hτ,hF,hχ,hFp,hFd,hFr,hχH,hχG,hν,hB,hres⟩ :=
    hinputs hf hf' hfloor hg heq hS hp i hj had hM
  have hsol' (t : ℝ) (ht : t ∈ Icc 0 S) :=
    hsol hf hfloor hg heq B i hi t (Icc_subset_Icc_right hS ht)
  refine from_bare ha hu (w_pos b i) (hsize i) hS hτ
    (BareTangent.matrix_regular (hu := hu) hS hM)
    (BareTangent.outer_family ha hu B n z y hi hS) hsol' (h.matched heq hj)
    hF hχ hFp hFd hFr hχH hχG hν hB hres (hWb.lower (Nat.zero_le _)) hreg ?_ ?_

  · intro x hx
    have hD := StripTimes.width_pos α (L b i)
    have hx' := hx.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (one_le_Q b (i+1)) (by decide : 900 ≤ 999)) hD.le)
    rw [hzero]
    exact (hinit m B n z y hi h₀ hS x hx').eq_of_nhds
  intro t ht x hx
  have hx' := hv t ht x (middle_in_strip hx)
  obtain ⟨_,_,_,_,h₁,h₂,_⟩ := hsize i
  exact slow_source htr h₀ hS ht (matched_clock hf heq hj (Icc_subset_Icc_right hS ht))
    (hone t ht) (hflat t ht) (hreg t ht) h₁ h₂ hx'

end GsqgSingular.BareGlue


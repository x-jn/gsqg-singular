/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.BareGlueDivision
public import GsqgSingular.BareGlueOne

@[expose] public section

/-!
# Recovery bounds in the actual moving chart
-/

noncomputable section
open Set Filter
open scoped ContDiff Topology Real
namespace GsqgSingular.BareGlue
open Scales LayerScale FrameChain SmoothStability SmoothLimit FiniteHistory
open Schauder (Window)
open TrialUpdate RecoveryEnergy
open GlobalEnergy (shifted SupBound FinReg)
open UniformDecay (time)
open EarlyProfile (Spatial)

variable {α b c C first B S m K : ℝ} {i n N : ℕ} {Ω : ℕ → Window}
  {hα : 1 < α} {hu : α < 2} {z : Trials Ω α b first c C} {y : ℕ → Stage b}
  {τ ℓ : ℕ → ℝ} {P V W Wb : Path}
open Causal.Observed (cutoff cutoff_pos)
open BareTangent (moving bareEstimate)
open PV.Convolution (component)
open GlobalEnergy (factor)

variable {k : ℕ} {f : Field} {Γ : Set Point} {Y : Velocity}
  {u : TorusFlow.Regular S (outerVelocity hα hu B n z y i)}

theorem cutoff_lt (ha : 1 < α) (b : ℝ) (i : ℕ) : cutoff α b i < frameRadius α b i := by
  have hl := L_pos b i
  have hα := zero_lt_one.trans ha
  have hd : 1 < frameRadius α b i := Real.one_lt_exp_iff.mpr (by positivity)
  change frameRadius α b i ^ (1-(α-1)/20) < _
  exact Real.rpow_lt_self_of_one_lt hd (by linarith)

theorem bare_glue (htime : Divided N S τ ℓ) (hs : S ≤ T b)
    (hconf : ∀ s ∈ Icc 0 S, Confined (frameRadius α b i) (W s - Wb s))
    (hR : ∀ s ∈ Icc 0 S, 2*span y first s (i+1)*frameRadius α b i < 1)
    (herror : ∀ s ∈ Icc 0 S,
      JetBound (3*frameRadius α b i) 7 ((P s ∘ (y i).F.A (w b i) s) - Wb s)
        (Real.exp (-400 * Q b (i+1)^k))) :
    (division hα hu B n z y i N τ ℓ P (W-Wb)).glue α first k y i W := by
  refine division_glue htime hs hconf hR ?_
  intro s ht
  have hd : 0 < frameRadius α b i := StripTimes.width_pos _ _
  rw [Real.rpow_natCast]
  exact ((herror s ht).lower (by decide) (by linarith)).mono (Real.exp_le_exp.mpr
    (by linarith [pow_nonneg (Q_pos b (i+1)).le k]))


theorem division_bounds_of_residual (htime : Divided N S τ ℓ) (hs : S ≤ T b)
    (hb : 40 ≤ b) (hm : 2 ≤ k) (hK : 493 ≤ K)
    (h : bareEstimate (moving (y i).F α (w b i) (cutoff α b i)
      (Schauder.amplitude z (i+1))) u (Schauder.amplitude z (i+1)) (Q b (i+1)) k f Γ P)
    (hconf : ∀ s ∈ Icc 0 S, Confined (frameRadius α b i) (V s))
    (hR : ∀ s ∈ Icc 0 S, 2*span y first s (i+1)*frameRadius α b i < 1)
    (hv : ∀ s ∈ Icc 0 S, ContDiff ℝ (8:ℕ) (V s) ∧ PlaneBound 8 (V s) (Q b (i+1)^K))
    (hzero : SupBound (w b i) 8 (paste (w b i) (1,0) f (V 0) -
      (Schauder.profile z (i+1)).val) (Real.exp (-90 * Q b (i+1)^k)))
    (hr : ∀ l < N+1, ∀ t ∈ Icc 0 (ℓ l),
      SupBound (span y first (t+τ l) (i+1)) 6 ((division hα hu B n z y i N τ ℓ P V).r l t)
        (Real.exp (-80 * Q b (i+1)^k))) :
    (division hα hu B n z y i N τ ℓ P V).bounds k (K+1) z y i := by
  have hx : 2 ≤ Q b (i+1) := by linarith [GlobalEnergy.large_Q hb (i+1)]
  have hj (l : ℕ) (hl : l < N+1) (t : ℝ) (ht : t ∈ Icc 0 (ℓ l)) :=
    profile_bound (w_pos b i) hs (hconf _ (htime.mem hl ht)) (hR _ (htime.mem hl ht))
      hx hK (htime.mem hl ht) h (hv _ (htime.mem hl ht)).1 (hv _ (htime.mem hl ht)).2
  refine Division.bounds_of_eight hb (by exact_mod_cast hm) (fun l hl t ht => (hj l hl t ht).2)
    (hj 0 (by omega) 0 ⟨le_rfl,(htime.2.2.2 0 (by omega)).1.le⟩).1 ?_ ?_
  · rw [division_initial htime,h.1,Real.rpow_natCast]
    exact hzero
  intro l hl t ht
  rw [Real.rpow_natCast]
  exact hr l hl t ht



def separatedYoung {M' : ℝ → MovingFrame.Mat} (α b : ℝ) (i : ℕ) (S : ℝ) (F : MovingFrame.Frame (T b) M')
    (θ : Path) (Y : Velocity) (K : ℝ) : Prop :=
  ∀ s ∈ Icc 0 S,
    NearFrame (F.δ (w b i) s) (F.e s) (frameRadius α b i) (θ s) ∧
    (∀ x, ‖x‖ ≤ 3*frameRadius α b i → 1/2 ≤ |x.2| →
      young F α (cutoff α b i) (w b i) s (θ s) x = Y s x) ∧
    ContDiff ℝ (6:ℕ) (Y s) ∧
    ∀ j, JetBound (2*frameRadius α b i) 6 (fun x => component j (Y s x)) (Q b (i+1)^K)

theorem division_residual (htime : Divided N S τ ℓ) (hs : S ≤ T b)
    (hb : 40 ≤ b) (hm : 2 ≤ k) (hK : 493 ≤ K) (hK' : K ≤ Q b (i+1))
    (hM : ContinuousOn (y i).M (Icc 0 S))
    (hU : TorusFlow.Family (fun s : Icc 0 S => outerVelocity hα hu B n z y i s))
    (h : bareEstimate (moving (y i).F α (w b i) (cutoff α b i)
      (Schauder.amplitude z (i+1))) u (Schauder.amplitude z (i+1)) (Q b (i+1)) k f Γ P)
    (hconf : ∀ s ∈ Icc 0 S, Confined (frameRadius α b i) (W s - Wb s))
    (hR : ∀ s ∈ Icc 0 S, 2*span y first s (i+1)*frameRadius α b i < 1)
    (hv : ∀ s ∈ Icc 0 S, ContDiff ℝ (8:ℕ) (W s - Wb s) ∧
      PlaneBound 8 (W s - Wb s) (Q b (i+1)^K))
    (hp : ∀ s ∈ Icc 0 S, ∀ x, ‖x‖ ≤ 3*frameRadius α b i → |x.2| ≤ 1/2 →
      P s ((y i).F.A (w b i) s x) = Wb s x ∧ W s x = 1)
    (hj : ∀ s ∈ Icc 0 S,
      JetBound (3*frameRadius α b i) 7 ((P s ∘ (y i).F.A (w b i) s) - Wb s)
        (Real.exp (-400 * Q b (i+1)^k)))
    (hy : separatedYoung α b i S (y i).F (TrialYoung.younger hα hu.le B n z (i+1)) Y K)
    (hcost : EarlyKernel.cost α ≤ Real.exp (Q b (i+1)^k))
    (hν : ∀ s ∈ Icc 0 S, |factor α (Schauder.amplitude z (i+1)) (span y first s (i+1))|
      ≤ 4 * H b (i+1))

    (hW : ∀ l < N+1, Track (ℓ l) 6 (shifted (τ l) W) (time (ℓ l) (shifted (τ l) W)))
    (hS : Track S 6 Wb (time S Wb))
    (hW' : ∀ l < N+1, ∀ t ∈ Icc 0 (ℓ l),
      let s := t + τ l
      accurate α (cutoff α b i) (factor α (Schauder.amplitude z (i+1)) (span y first s (i+1)))
        (frameRadius α b i) (Q b (i+1)^k)
        (wind (y i).F (w b i) (outerVelocity hα hu B n z y i) s + Y s)
        (W s) (time (ℓ l) (shifted (τ l) W) t))
    (hS' : ∀ s ∈ Icc 0 S,
      accurate α (cutoff α b i) (factor α (Schauder.amplitude z (i+1)) (span y first s (i+1)))
        (frameRadius α b i) (Q b (i+1)^k)
        (wind (y i).F (w b i) (outerVelocity hα hu B n z y i) s) (Wb s) (time S Wb s))
    (hreg : (division hα hu B n z y i N τ ℓ P (W-Wb)).regular S) :
    ∀ l < N+1, ∀ t ∈ Icc 0 (ℓ l),
      SupBound (span y first (t+τ l) (i+1)) 6
        ((division hα hu B n z y i N τ ℓ P (W-Wb)).r l t)
        (Real.exp (-80 * Q b (i+1)^k)) := by
  intro l hl t ht
  let s := t + τ l
  have ht' : s ∈ Icc 0 S := htime.mem hl ht
  have Ht := htime.2.2.2 l hl
  obtain ⟨h₁,h₂⟩ := subtract_rate Ht.1 Ht.2.1 Ht.2.2 (hW l hl) hS
  have He := division_residual_eq (V := W-Wb) (hα := hα) (hu := hu) (B := B) (n := n) (z := z)
    htime hs hM (bare_track h 6) hconf hR hl h₁ ht
  have Hr := hreg.2.2.2.1 l hl t ht
  rw [He] at Hr ⊢
  have Hq := one_le_Q b (i+1)
  have Hb : 4 ≤ Q b (i+1)^k := by
    have H := GlobalEnergy.large_budget hb (show 2 ≤ (k:ℝ) by exact_mod_cast hm) (i+1)
    rw [Real.rpow_natCast] at H
    linarith
  have Hν := wave_cost hb (show 2 ≤ (k:ℝ) by exact_mod_cast hm) (i+1) (hν s ht')
  rw [Real.rpow_natCast] at Hν
  have Hk := power_room Hq (show 0 ≤ K by linarith) hK' (pow_le_pow_right₀ Hq hm)
  have H₀ := Real.rpow_nonneg (Q_pos b (i+1)).le K
  have Hθ := younger_regular hα hu.le B n z (i+1) (Icc_subset_Icc_right hs ht')
  obtain ⟨hN,hY,hY₁,hY₂⟩ := hy s ht'
  have Hv := h₁.confined_rate Ht.1 (fun r hr => hconf _ (htime.mem hl hr)) ht

  refine single_bound (p := time S Wb s) (r := time (ℓ l) (shifted (τ l) (W-Wb)) t)
    (g := Wb s) (v := W s - Wb s) (t := s) hα hu (cutoff_pos α b i) (cutoff_lt hα b i) (w_pos b i) hs ht'
    (hR _ ht') hU h (hconf _ ht') Hv (Hθ.1.of_le (by simp)) Hθ.2 hN hY hY₁ hY₂
    (fun x hx he => (hp _ ht' x hx he).1) ?_ Hr (hS.value ht') (hv _ ht').1 Hb hcost Hν
    H₀ Hk H₀ Hk (hj _ ht') (hv _ ht').2 ?_ (hS' _ ht')
  · intro x hx he
    rw [Pi.sub_apply,show Wb s x + (W s x - Wb s x) = W s x by abel]
    exact (hp _ ht' x hx he).2
  · rw [show Wb s + (W s - Wb s) = W s by abel,h₂ t ht]
    exact hW' l hl t ht

end GsqgSingular.BareGlue

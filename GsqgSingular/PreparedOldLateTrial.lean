/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.PreparedOldLateStage
public import GsqgSingular.PreparedOldPaths
public import GsqgSingular.OldFieldClockTrial

@[expose] public section

/-!
# One projection and one prepared potential at a finite trial

The same old field is used on the slow interval and in the two
evaluations of the late residual. Agreement with the unprojected
old velocity is asserted only when its geometry is realized.
-/

noncomputable section
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1200000
open Set Real Filter
open scoped ContDiff
namespace GsqgSingular.PreparedOld.Late
open GsqgSingular.Scales FrameChain Causal.Exterior
open StripTimes (exponent width q)
open PacketBudget (boxSize radius mass)
open OldField (MovingMatch Realized)
open LateGraph (Moving)
open TrialYoung (outer movingData)
open TrialUpdate (Trials packetRate)
open ClockContinuity (lam oldTime)
open PreparedYoung (spanBox rate)
variable {α C c H₀ c₀ τ lo hi : ℝ}

theorem trial (ha : 1 < α) (hu : α < 2)
    (hc : 0 < c) (hH : 1 ≤ H₀) (ht : 0 < τ) (ht' : τ ≤ 1)
    (hlo : 0 < lo) (hhi : lo ≤ hi) (hc₀ : 0 < c₀) (hC : 0 < C) (N m : ℕ) :
    ∃ C₀ : ℝ, 1 ≤ C₀ ∧ ∀ᶠ b : ℝ in atTop, ∀ first : ℝ, 0 < first →
    ∀ (W : ℕ → Schauder.Window) (U : ℝ) (n i : ℕ)
      (y : Trials W α b first c H₀ → Stage b), FrameChain.Family y →
    (∀ z, (y z).admissible c H₀ τ i) →
    let X := Trials W α b first c H₀
    let l := L b i
    let Y := fun v : X × Causal.Time (T b) =>
      outer ha hu U n i (radius α 20 l) v.1 (y v.1) v.2
    let F := fun x => (y x).F
    let a := fun z => movingData ha hu.le U n i z (y z)
    ∃ R : X → Causal.Time (T b) → Input α C₀ l,
      Continuous (Function.uncurry R) ∧
      (∀ v u, sqError (boxSize α l) (coord (Function.uncurry R v) [])
        (coord (Function.uncurry R u) []) ≤ sqError (boxSize α l) (Y v) (Y u)) ∧
      (∀ v, Realized α (width α l) (radius α 20 l) (boxSize α l) (Y v) →
        ∀ w, EqOn (coord (Function.uncurry R v) w) (within (boxSize α l) w (Y v))
          (box (boxSize α l))) ∧
      (∀ v, Realized α (width α l) (radius α 20 l) (boxSize α l) (Y v) →
        ∀ k : ℝ, 0 < k → k ≤ exp ((2*H₀+1)*l) →
        ∀ j : ℕ, (j:ℝ) ≤ 50000 * mass C l →
        ∀ z : Point, |z.1| ≤ boxSize α l → |z.2| ≤ 2 →
          ‖iteratedFDeriv ℝ j (speed C H₀ k (Function.uncurry R v)) z -
            iteratedFDeriv ℝ j (Y v) z‖ ≤ exp (-50000*mass C l)) ∧
      ∀ f ∈ Icc lo hi, ∀ {Γ B D : ℝ}, 1 ≤ Γ → 1 ≤ B → 1 ≤ D →
        B ≤ q l ^ N → D ≤ q l ^ N →
        ∃ (t : X → ℝ) (Q : X → Moving),
          Paths C H₀ m R (fun x s => lam f F x s) ∧
          (∀ x, t x ∈ Ioo (T b-τ*l^40/H b i) (T b) ∧ lam f F x (t x) = q l ^ exponent α ∧
            ∀ s ∈ Icc (T b-τ*l^40/H b i) (T b), lam f F x s = q l ^ exponent α → s = t x) ∧
          ClockContinuity.Coefficients α (q l * H b i) f (q l) F (fun x => (y x).ref) t ∧
          PreparedYoung.ClockCertificate α (q l * H b i) f l (exponent α) F t ∧
          (∀ σ : X → spanBox l → Icc 0 (T b),
            (∀ x s, (σ x s : ℝ) = oldTime α (q l * H b i) F t x s) →
              Paths C H₀ m (fun x s => R x (σ x s)) (rate α (q l * H b i) f l F t)) ∧
          PreparedYoung.FullEstimate α (q l * H b i) f C H₀ l m (16*packetRate α c) F t a ∧
          Continuous (fun x => (Q x).a) ∧
          (∀ x, MovingMatch α H₀ c₀ f Γ B D i (y x) (t x) (Q x)) ∧
          ∀ ε : ℝ, 0 < ε → ε ≤ 1/10 → Physical Q ε α C H₀ i m R y t f := by
  obtain ⟨C₀,h₀,htrial⟩ := OldField.trial_family ha hu hc hH ht ht' hlo hhi hc₀ C m
  have hH' := zero_le_one.trans hH
  refine ⟨C₀,h₀,?_⟩
  filter_upwards [htrial,eventually_ge_atTop 8,
    eventually_all_L (Real.tendsto_exp_atTop.eventually_ge_atTop (4*hi)),
    eventually_all_L (field_close_growing ha hu hH' hC h₀),
    eventually_all_L (paths ha hu hH' hC h₀ hlo m),
    eventually_all_L (ready ha hu hH' hC h₀ hlo (exponent α) c₀ N m)]
      with b htrial hb he hv hp hr
  intro first hf W U n i y hy had X l Y F a
  obtain ⟨R,hR,hL,hfix,hfull⟩ := htrial first hf W U n i y hy had
  refine ⟨R,hR,hL,hfix,?_,?_⟩
  · intro v hy k hk hmax
    exact hv i (Function.uncurry R v) k hk hmax (Y v) (hfix v hy [])
  intro f hfm Γ B D hΓ hB hD hB' hD'
  obtain ⟨t,Q,hx,hw,hc,hy,hcont,_,_,hmatch⟩ := hfull f hfm hΓ hB hD
  let _ : Nonempty (Causal.Time (T b)) := ⟨⟨0,le_rfl,(T_pos b).le⟩⟩
  have hs := hp i R (fun x s => lam f F x s) hR hw.physical.frequency
    (fun x s => PreparedYoung.stage_frequency hb hlo hfm (had x) (he i) s.property)
  refine ⟨t,Q,hs,hx,hw,hc,?_,hy,hcont,hmatch,fun _ hε hε' =>
    ((hr i).at_stage hε hε' hR hc hfm.1 hcont hmatch hB' hD').physical hmatch⟩
  intro σ hσ
  obtain ⟨σ',hσ',hj,hk,_,_⟩ := hc
  have heq : σ = σ' := by
    funext x s
    exact Subtype.ext ((hσ x s).trans (hσ' x s).symm)
  subst σ'
  let _ : Nonempty (spanBox (L b i)) := ⟨⟨0,neg_nonpos.mpr (sq_nonneg _),le_rfl⟩⟩
  refine hp i _ _ (hR.comp (continuous_fst.prodMk hj)) hk ?_
  intro x s
  have h := PreparedYoung.stage_frequency hb hlo hfm (had x) (he i) (σ x s).property
  rw [hσ] at h
  exact h

end GsqgSingular.PreparedOld.Late

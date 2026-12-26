/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.MovingProfileRawTrace
public import GsqgSingular.MovingProfileSlow
public import GsqgSingular.MovingProfileSchedule

@[expose] public section

/-!
# Physical row hypotheses from the actual corrected graphs

The graph data determine the terminal scalar before the early
equation is solved. Its order-eight bound is unconditional on all
admissible rows. The remaining jets are only requested at their
respective scale thresholds.
-/

noncomputable section
open Set Filter
open scoped ContDiff
namespace GsqgSingular.MovingProfile

open Scales FrameChain
open EarlyEnergy (Parameters Selected order project project_cont youngPath)
open EarlyEnergy.Stream.Joining (trace_orders)
open SmoothStability FiniteHistory
open TrialUpdate (Domain packetRate)
open TimeChange (freq)
open StripTimes (exponent)
open GraphLevel (signedDensity scalarPath Admissible Event)
open SlowGraph (Profile Prepared continuous_slice)
open LateProfile (halfPeriod)
open LateProfile.Initial (joiningExponent)
open LateProfile.Plane (Samples Overlap copy)
open PV.Convolution (taper)

variable {e c τ κ K C₀ Dg Q₀ C' R β b : ℝ} {N j l m i : ℕ} {φ : ℝ → ℝ}

set_option maxRecDepth 6000
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 180000

set_option maxHeartbeats 900000 in
theorem joint_raw {a : Parameters} {X : Type} [TopologicalSpace X] [FirstCountableTopology X]
    {Y : X → Stage b} {θ : X → Path}
    {P : C(X × Icc 0 (T b), PreparedOld.Input a.α C₀ (L b i))} {F : RowFamily a b i X}
    {P₀ : Profile a.α e N} (h : Prepared P₀ a.C a.H C₀ a.lo a.hi R j (L b i))
    (hR : 1 ≤ R) (hj : N ≤ j) (hwin : extent a (L b i) < halfPeriod a.H (L b i))
    (ht : Timed a C₀ c τ b m i Y θ P F) (Z : X → Event → ℝ) :
    let hP := project_cont P
    let Zb := fun x => h.sheet (F.frame x) (T_pos b) (continuous_slice (p := a.tune 8) (X := EarlyEnergy.project P) hP x)
    let lam := fun x => TimeChange.freq F.f (T b) (Y x).F.g
    let size := halfPeriod a.H (L b i)
    let U := fun x => scalarPath (signedDensity P₀.φ) (lam x) (copy size (Z x) (Zb x))
    Samples e (fun z : X × Icc (0:ℝ) 1 => lam z.1) (sampleTime F) (fun z => Z z.1) →
    (∀ x, LateInput a e κ K C₀ c Dg Q₀ F.f (F.S x) P₀.φ i (Y x) (project P x)
      (θ x) (Z x) (Zb x)) →
    Joint 1 (fun x t => U x (F.S x+(T b-F.S x)*t)) := by
  intro hP Zb lam size U hZ hinput
  have ho (x : X) :
      Admissible e (Icc (F.S x) (T b)) (signedDensity P₀.φ) (Z x) ∧
      Overlap e (Icc (F.S x) (T b)) (extent a (L b i)) size (Z x) (Zb x) := by
    obtain ⟨_,_,_,_,_,_,h₀,h₁,_⟩ := hinput x
    exact ⟨h₀,h₁⟩
  have hb (x : X) := h.window_admissible (F.frame x) (T_pos b)
    (continuous_slice (p := a.tune 8) (X := EarlyEnergy.project P) hP x) (ht.1 x).2.2.1.2
  refine joint_late (lam := lam) P₀.bump (fun x => (F.endTime x).2) (fun x => (ho x).1)
    hb (fun x => (ho x).2) hwin ht.sample_frequency hZ ?_
  have hsb := h.samples_on_window (X := project P) F (T_pos b) hP hR hj
  simp only [ht.frequency] at hsb
  exact hsb

set_option maxHeartbeats 3000000 in
theorem prepared_of_raw (a : Parameters) (P₀ : Profile a.α e N) (A D V : ℕ → ℝ)
    (hc : 0 < c) (ht : 0 < τ) (ht' : τ ≤ 1)
    (hρ : P₀.ρ = taper) (hφ : P₀.φ = φ) (hn : 14 ≤ N)
    (hl : a.C = l) (hl' : 0 < l) (hβ : 1 ≤ β)
    (hD : P₀.levelBound 13 ≤ a.D)
    (hD' : ∀ k, P₀.levelBound (order k+1+1) ≤ D k)
    (hA : ∀ k, exponent a.α ≤ A k)
    (hV : ∀ k, joiningExponent (A k) (order k) ≤ V k)
    (hbase : joiningExponent (A 8) 11 ≤ a.V)
    (hraw : Raw a c C' τ e κ K φ m P₀ A) :
    PreparedRows a c C' τ β e κ K φ l m := by
  subst φ
  intro C₀ hC₀
  obtain ⟨Dg,Q₀,R,j,B₀,r,hg,hQ,hR,hj,hB₀,hinput⟩ := hraw C₀ hC₀
  obtain ⟨r₁,_,hr₁,htr⟩ := trace_orders a P₀.bump P₀.positive P₀.small
    A B₀ D V r hA hB₀ hV hbase
  obtain ⟨w,_,hw,hslow⟩ := slow_profiles a P₀ V r₁ hρ hn hR hj hC₀ hD hD'
  have hlate := raw_trace a P₀ (by omega) hR hj hl hl' hC₀ hg hQ hβ hc ht.le ht' κ K
  refine ⟨P₀.levelBound 40,Dg,D,V,w,hg,?_⟩
  filter_upwards [hinput,hlate,eventually_ge_atTop (8:ℝ),
    eventually_all_L htr,eventually_all_L hslow,eventually_all_L (room a),
    eventually_all_L (eventually_ge_atTop (r 8))]
    with b hgraph he hb htr' hsl hroom h₈
  intro first B cap n i Y P hf hf' hwidth hB hi hY had sel
  let X := Domain a.α b first c a.H cap
  let _ : TopologicalSpace.PseudoMetrizableSpace Smooth :=
    observe_embedding.toIsInducing.pseudoMetrizableSpace
  let θ := youngPath a B n i Y
  obtain ⟨h,hs⟩ := hsl i
  obtain ⟨f,hf₀,hcorr⟩ := hgraph hf hf' hwidth hB hi hY had sel h
  obtain ⟨F,hF,hclock⟩ := frames sel.toAvailable hb ht.le ht' hY had f hf₀
  obtain ⟨Z,hz,hraw'⟩ := hcorr F hF hclock
  let hP := project_cont P
  let Wb := h.family F (T_pos b) hP
  let Zb := fun x => h.sheet (F.frame x) (T_pos b) (continuous_slice (p := a.tune 8) (X := EarlyEnergy.project P) hP x)
  let lam := fun x => TimeChange.freq F.f (T b) (Y x).F.g
  let size := halfPeriod a.H (L b i)
  let U := fun x => scalarPath (signedDensity P₀.φ) (lam x) (copy size (Z x) (Zb x))
  obtain ⟨hc₀,hbg⟩ := hs h F (T_pos b) hP θ (fun x => sel.whole (F.frame x) rfl x)
  have hc₁ := joint_raw (κ := κ) (K := K) (Dg := Dg) (Q₀ := Q₀)
    h hR hj (hroom i).1 hclock Z hz (fun x => (hraw' x).1)
  refine ⟨F,Wb,U,hc₀,hc₁,?_⟩
  intro x d θx s
  obtain ⟨hfit,hpos,hjoin⟩ := hclock.1 x
  obtain ⟨hinit,hcb,hflat,hs₀,htrack,hup⟩ := hbg x
  obtain ⟨hdata,z,hfull,hb₀,hbounds⟩ := hraw' x
  obtain ⟨hjoin₀,higher⟩ := htr' i z (F.S x) (Wb x) (U x (F.S x))
    hfull hb₀ (hbounds 8 (h₈ i))
  have hsrc (t) (ht₀ : t ∈ Icc 0 (T b)) :=
    And.intro (sel.source.1.1 x t ht₀) (sel.source.2 x t ht₀).2.2.2
  refine ⟨hfit,hpos,hjoin,hinit,hcb,hflat,hs₀,htrack,⟨hjoin₀,?_⟩,?_⟩
  · intro k hk
    exact ⟨hup k hk,higher k ((hw k).trans hk)
      (hbounds k ((hr₁ k).trans ((hw k).trans hk)))⟩
  exact he i (B := B) h F hP x (Y x) (Z x) hi.le (had x) hfit hjoin hsrc hdata

end GsqgSingular.MovingProfile
end

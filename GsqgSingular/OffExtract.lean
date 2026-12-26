/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.OffLocal
public import GsqgSingular.OffLimitPair
public import GsqgSingular.OffContinuous
public import GsqgSingular.StrictPeakScale

@[expose] public section

/-! # All spatial derivatives on the closed, punctured cylinder -/

noncomputable section
open Set Filter
open scoped Topology
namespace GsqgSingular.OffCenter

open MeasureTheory Metric SmoothLimit SmoothStability
open Scales LayerScale FrameChain TrialUpdate
open FiniteHistory (datum strip caps physical)
open StripLimit (Expansion InitialJets)
open scoped ContDiff ENNReal Topology
variable {α b first c C c' C' S r t : ℝ} {W : ℕ → Schauder.Window}
  {q : StripLimit.Profile} {g : LayerScale.Rows} {a : StripLimit.Amplitude}
  {θ : ℕ → Path} {u : ℕ → Velocity}
  {f : ℕ → Smooth} {i j k n m : ℕ}

set_option maxHeartbeats 2000000
set_option maxRecDepth 7500

open StripLimit (closeScalar)
variable {p : Smooth} {φ : ℕ → ℕ} {χ : Path} {v : Velocity} {z : Field}
  {M : ℝ} {A B : ℝ → ℝ}

/-- We use the subsequence already selected for the strict maximum. -/
theorem extract (ha : 1 < α) (hu : α < 2)
    (hs : ∀ n, Solves α (f n).val S (θ n) (u n))
    (h : Simultaneous S θ u)
    (hφ : StrictMono φ) (hp : Tendsto (f ∘ φ) atTop (𝓝 p))
    (o : StrictPeak.Outcome α S (center p.val) χ v z M A B) :
    SpatiallySmooth S (closeScalar S χ z) ∧ VectorSmooth S v := by
  have hS := o.blowup.2.1
  have solves (s : ℝ) (hs₀ : 0 < s) (hsS : s < S) : Solves α (center p.val) s χ v :=
    o.maximal.solves s hs₀ (((ENNReal.ofReal_lt_ofReal_iff hS).mpr hsS).trans_eq
      o.blowup.2.2.1.symm)

  have conv (t : ℝ) (ht : t ∈ Ico 0 S) (x : Point) :
      Tendsto (fun n => θ (φ n) t x - mean p.val) atTop (𝓝 (closeScalar S χ z t x)) ∧
      Tendsto (fun n => u (φ n) t x) atTop (𝓝 (v t x)) := by
    obtain ⟨s,hts,hsS⟩ := exists_between ht.2
    have hs₀ := ht.1.trans_lt hts
    have ht' : t ∈ Icc 0 s := ⟨ht.1,hts.le⟩
    have h' := Shift.solves_sub_const (solves s hs₀ hsS) (-mean p.val)
    rw [show (fun x => center p.val x - -mean p.val) = p.val by
      funext y; simp [center]] at h'
    have hj := fun n => Lifetime.restrict (hs (φ n)) hs₀ hsS.le
    refine ⟨?_,SmoothLimit.velocity_limit ha hu.le hp hj h' ht' x⟩
    obtain ⟨y,hy,k,rfl⟩ := Quotient.exists_cell x
    simp only [(hj _).periodic t ht' y k, closeScalar, ite_eq_left ht.2,
      (solves s hs₀ hsS).periodic t ht' y k]
    have h₀ := (SmoothLimit.closed_convergence ha hu.le hp hj h').1.at_point ht' hy
    simpa only [sub_neg_eq_add,add_sub_cancel_right] using h₀.sub_const (mean p.val)

  obtain ⟨h₁,h₂,h₃⟩ := h.fields
  have hU (n : ℕ) (t : ℝ) (ht : t ∈ Ico 0 S) : ContDiff ℝ ∞ (u (φ n) t) :=
    (hs (φ n)).velocitySmooth.comp_contDiff ((contDiff_const (c := t)).prodMk contDiff_id)
      (fun _ => ⟨Ico_subset_Icc_self ht,trivial⟩)
  constructor
  · exact terminal_smooth hS
      (fun n t ht => (Lifetime.slice (hs (φ n)) (Ico_subset_Icc_self ht)).1.sub contDiff_const)
      (close_continuous solves o.regular.continuous o.trace)
      (fun t ht y => (conv t ht y).1)
      ((h₁.along hφ).sub_const (mean p.val))
  · exact SpatiallySmooth.pair
      (terminal_smooth hS (fun n t ht => (hU n t ht).fst) o.velocity.1.fst
        (fun t ht y => (conv t ht y).2.fst_nhds) (h₂.along hφ))
      (terminal_smooth hS (fun n t ht => (hU n t ht).snd) o.velocity.1.snd
        (fun t ht y => (conv t ht y).2.snd_nhds) (h₃.along hφ))

end GsqgSingular.OffCenter


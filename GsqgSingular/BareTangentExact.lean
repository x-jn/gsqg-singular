/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.BareTangentMatched

@[expose] public section

/-!
# Exact transport of the support and of the plateau

The estimates for the moving strip use a closed box in the initial cell.
The profile, its time derivative and its residual are in fact supported
in the transported support of the seed. This also holds at both endpoints
with the relative time derivative.
-/

noncomputable section
open Set Filter
open scoped Topology
namespace GsqgSingular.BareTangent

open TorusFlow

variable {T a Q : ℝ} {m : ℕ} {U : Velocity} {u : Regular T U}
    {K : Parameters} {f : Field} {S V : Set Point} {F : Path} {x : Point}

theorem bareEstimate.stationary (h : bareEstimate K u a Q m f S F)
    (hu : Family (fun s : Icc 0 T => U s))
    (hV : IsOpen V) {c : ℝ} (hc : ∀ y ∈ V, f y = c)
    (q : Icc 0 T) (hx : x ∈ transported u V q) :
    F q x = c ∧ timeRate T F q x = 0 ∧ fderiv ℝ (F q) x = 0 := by
  have hp := h.2.2.2.2.1 V hV c hc
  let X : Velocity := fun t => if ht : t ∈ Icc 0 T then flow u ⟨t,ht⟩ (start u) else 0
  have he (s : Icc 0 T) : X s = flow u s (start u) := dite_eq_left s.property
  have hX : Family (fun s : Icc 0 T => X s) := by
    rw [show (fun s : Icc 0 T => X s) =
      (fun s : Icc 0 T => fun x : Point => flow u s (start u) x) from funext he]
    exact family_flow (P := Icc 0 T) (U := fun _ => U) (fun _ => u)
      (hu.reindex continuous_snd) continuous_id (continuous_const (y := start u))
  have hq : X q x ∈ V := by
    rw [he]
    exact (transported_mem u V q x).mp hx
  have hv : ∀ᶠ z in 𝓝 (X q x), z ∈ V := hV.mem_nhds hq
  have ht : (fun s => F s x) =ᶠ[𝓝[Icc 0 T] q.val] (fun _ => c) := by
    have hcont := time_continuous (F := X) hX x q.val q.property
    filter_upwards [hcont.tendsto.eventually hv, self_mem_nhdsWithin] with s hs hi
    refine hp ⟨s,hi⟩ x ((transported_mem u V ⟨s,hi⟩ x).mpr ?_)
    rw [← he]
    exact hs
  have hs : F q =ᶠ[𝓝 x] (fun _ => c) := by
    filter_upwards [(transported_open u hu hV q).mem_nhds hx] with y hy
    exact hp q y hy
  exact ⟨hp q x hx, by rw [timeRate, ht.derivWithin_eq_of_mem q.property]; simp,
    by rw [hs.fderiv_eq]; simp⟩

theorem bareEstimate.supports (h : bareEstimate K u a Q m f S F)
    (hu : Family (fun s : Icc 0 T => U s)) (q : Icc 0 T) :
    tsupport (F q) ⊆ transported u (tsupport f) q ∧
    tsupport (timeRate T F q) ⊆ transported u (tsupport f) q ∧
    tsupport (residual T a K U F q) ⊆ transported u (tsupport f) q := by
  have hclosed := transported_closed u hu (isClosed_tsupport f) q
  have hz (x : Point) (hx : x ∉ transported u (tsupport f) q) :
      F q x = 0 ∧ timeRate T F q x = 0 ∧ fderiv ℝ (F q) x = 0 := by
    refine h.stationary hu (isClosed_tsupport f).isOpen_compl ?_ q ?_
    · intro y hy
      exact of_not_not (fun hne => hy (subset_closure (show y ∈ Function.support f from hne)))
    · exact (transported_mem u (tsupport f)ᶜ q x).mpr
        (fun hm => hx ((transported_mem u (tsupport f) q x).mpr hm))
  refine ⟨closure_minimal ?_ hclosed, closure_minimal ?_ hclosed, closure_minimal ?_ hclosed⟩
  · intro x hx
    exact of_not_not fun hn => hx (hz x hn).1
  · intro x hx
    exact of_not_not fun hn => hx (hz x hn).2.1
  · intro x hx
    by_contra hn
    obtain ⟨_,ht,hd⟩ := hz x hn
    apply hx
    unfold timeRate at ht
    rw [residual, ht, hd]
    simp

theorem bareEstimate.exact_support (h : bareEstimate K u a Q m f S F)
    (hu : Family (fun s : Icc 0 T => U s)) :
    bareEstimate K u a Q m f (tsupport f) F := by
  refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, ?_⟩
  intro q
  obtain ⟨hs, he, _, hb⟩ := h.2.2.2.2.2 q
  exact ⟨hs, he, (h.supports hu q).1, hb⟩

open FrameChain Scales

theorem recoveredEstimate.matched_supports
    {α b first c C B t : ℝ} {φ : ℝ → ℝ} {n i : ℕ}
    {W : ℕ → Schauder.Window} {z : TrialUpdate.Trials W α b first c C}
    {y : ℕ → Stage b} {ha : 1 < α} {hu : α < 2}
    {hi : i ≤ n} {h₀ : 0 < t} {hS : t ≤ Scales.T b}
    (h : recoveredEstimate ha hu φ m B n z y hi h₀ hS)
    (hm : RecoveryEnergy.Matched n z y) (hj : i+1 ≤ n) (q : Icc 0 t) :
    let P := barePath ha hu φ m B n z y hi h₀ hS
    let a := Schauder.amplitude z (i+1)
    let K := moving (y i).F α (w b i) (Causal.Observed.cutoff α b i) a
    let E := transported (outer_regular ha hu B n z y hi h₀ hS) (tsupport (P 0)) q
    tsupport (P q) ⊆ E ∧ tsupport (timeRate t P q) ⊆ E ∧
      tsupport (residual t a K (RecoveryEnergy.outerVelocity ha hu B n z y i) P q) ⊆ E := by
  dsimp only
  rw [barePath_zero]
  exact (h.matched hm hj).supports (outer_family ha hu B n z y hi hS) q

end GsqgSingular.BareTangent

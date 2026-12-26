/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.WeightedStepSliceLift
public import GsqgSingular.WeightedStepFirst

@[expose] public section

/-!
# The smooth initial boundary graph

The fixed-scale qualitative statement is independent of the thresholds
in the estimates of very high derivatives. Both selections have
bounded horizontal support on this boundary, even on the first lattice.
-/

noncomputable section
namespace GsqgSingular.WeightedStep

open Set Filter MeasureTheory Propagator Hyperplane Horizontal.VerticalJet
open Horizontal (value)
open Horizontal.Capped (Grid)
open Band (density Scales)
open scoped ContDiff ComplexConjugate

variable {α ε R s δ k L f D : ℝ} {φ : ℝ → ℝ} {M : ℕ}
    (w : StripProfile α ε φ) (σ : Scales (α-1) R ε)

theorem smooth_bar {z : Jet (domain ε) M} (h : w.SmoothGraph (w.embed M z)) :
    w.SmoothGraph (w.embed M (barJet z)) := by
  intro m
  obtain ⟨x,hx⟩ := h m
  refine ⟨barJet x,?_⟩
  apply Lp.ext
  filter_upwards [w.embed_ae (barJet x),w.embed_ae (barJet z),w.embed_ae x,w.embed_ae z]
    with y h₁ h₂ h₃ h₄
  rw [hx] at h₃
  rw [h₁,h₂,value_bar,value_bar,←h₃,←h₄]

theorem smooth_zero : w.SmoothGraph 0 :=
  fun _ => ⟨0,map_zero _⟩

variable [IsProbabilityMeasure (density φ)]
    {S : Schedule s 0 δ}
    {U : ℝ → Graph (density φ) →L[ℝ] Graph (density φ)} {Y : ℝ → Graph (density φ)}
    {F : Family ε M s}

theorem selected_smooth
    (hi : ∀ k, 0 < k → ∀ N, MovingInitial w σ S (U k) (Y k) L f D k N (F k N))
    (hb : ∀ k N, F (-k) (barPath N) = barPath (F k N)) (h₀ : ∀ N, F 0 N = 0)
    (k : ℝ) (N : Course ε M s) :
    w.SmoothGraph (w.embed M (extend (F k N) s)) := by
  have hp (k : ℝ) (hk : 0 < k) (N : Course ε M s) :
      w.SmoothGraph (w.embed M (extend (F k N) s)) := by
    rcases lt_or_ge (7/2) k with h | h
    · rw [(hi _ hk N).1 h,map_zero]
      exact smooth_zero w
    · obtain ⟨v,hv⟩ := (hi _ hk N).2 h
      unfold LowInitial at hv
      rw [hv]
      exact w.smooth_window_initial σ v _
  rcases lt_trichotomy k 0 with hk | hk | hk
  · have he := hb (-k) (barPath N)
    rw [neg_neg,barPath_barPath] at he
    rw [he,extend_bar,Function.comp_apply,barMap_apply]
    exact smooth_bar w (hp _ (neg_pos.mpr hk) _)
  · subst k
    rw [h₀,extend_zero,Pi.zero_apply,map_zero]
    exact smooth_zero w
  · exact hp _ hk N

theorem first_smooth (F : Family ε M s)
    (ht : ∀ n k N, SmoothTrace w (firstTraceCost w σ n) n (extend (F k N) s))
    (k : ℝ) (N : Course ε M s) :
    w.SmoothGraph (w.embed M (extend (F k N) s)) := by
  intro m
  obtain ⟨x,hx,_⟩ := ht m k N
  exact ⟨x,hx⟩

variable (G : Grid) (N : ℤ → Course ε M s)

def startCoeffs (N : ℤ → Course ε M s) (j : ℤ) : Jet (domain ε) M :=
  extend (N j) s

def boundary (G : Grid) (F : Family ε M s) (N : ℤ → Course ε M s) (j : ℤ) :=
  extend (F (G.freq j) (N j)) s

omit [IsProbabilityMeasure (density φ)] in
theorem boundary_cut (hz : ∀ k X, 7/2 < |k| → extend (F k X) s = 0) :
    CutAt G (7/2) (boundary G F N) :=
  fun _ h => hz _ _ h

omit [IsProbabilityMeasure (density φ)] in
theorem boundary_hermitian (hb : ∀ k X, F (-k) (barPath X) = barPath (F k X))
    (hn : ∀ j, N (-j) = barPath (N j)) (j : ℤ) :
    boundary G F N (-j) = barJet (boundary G F N j) := by
  rw [boundary,boundary,G.freq_neg,hn,hb,extend_bar,Function.comp_apply,barMap_apply]

omit [IsProbabilityMeasure (density φ)] in
theorem boundary_reflection (hs : s ≤ 0)
    (hb : ∀ k X, F (-k) (barPath X) = barPath (F k X))
    (ho : ∀ k X, EvenPotential X → OddCoefficient (F k X))
    (hn : ∀ j, N (-j) = barPath (N j)) (hev : ∀ j, EvenPotential (N j))
    (j : ℤ) {y : ℝ} (hy : y ∈ domain ε) :
    value 0 (boundary G F N (-j)) (-y) = -value 0 (boundary G F N j) y := by
  rw [boundary_hermitian G N hb hn,value_bar,boundary,extend_on _ (left_mem_Icc.mpr hs),
    ho _ _ (hev j) _ y hy]
  simp

omit [IsProbabilityMeasure (density φ)] in
theorem boundary_regular (hs : s ≤ 0)
    (ht : ∀ k X, w.SmoothGraph (w.embed M (extend (F k X) s)))
    (hz : ∀ k X, 7/2 < |k| → extend (F k X) s = 0)
    (hb : ∀ k X, F (-k) (barPath X) = barPath (F k X))
    (ho : ∀ k X, EvenPotential X → OddCoefficient (F k X)) (h₀ : ∀ X, F 0 X = 0)
    (hn : ∀ j, N (-j) = barPath (N j)) (hev : ∀ j, EvenPotential (N j)) :
    let Z := slice G (boundary G F N)
    ContDiffOn ℝ ∞ (fun z : ℝ × ℝ => (Z z.1 z.2).re) (univ ×ˢ domain ε) ∧
    (∀ x y, ((Z x y).re:ℂ) = Z x y) ∧
    (∀ x y, Z (x+G.period) y = Z x y) ∧
    (∀ x, ∀ y ∈ domain ε, Z (-x) (-y) = -Z x y) ∧
    (∀ y, (∫ x in G.cell, Z x y) = 0) ∧
    (∀ j y, (∫ x in G.cell, Horizontal.Capped.phase G (-j) x * Z x y) =
      (G.period:ℂ) * value 0 (boundary G F N j) y) := by
  intro Z
  have h := boundary_cut G N hz
  have hzero : boundary G F N 0 = 0 := by
    rw [boundary,G.freq_zero,h₀,extend_zero,Pi.zero_apply]
  exact ⟨h.real_smooth w (fun _ => ht _ _),slice_real G (boundary_hermitian G N hb hn),
    slice_period _ _,fun x _ hy => slice_odd G
      (fun j => boundary_reflection G N hs hb ho hn hev j hy) x,
    h.mean_zero hzero,h.invert⟩

variable (K : ℝ)

omit [IsProbabilityMeasure (density φ)] in
theorem trim_hermitian (h : ∀ j, N (-j) = barPath (N j)) (j : ℤ) :
    (labels G K).indicator N (-j) = barPath ((labels G K).indicator N j) := by
  by_cases hj : j ∈ labels G K
  · rw [indicator_of_mem ((label_neg G K j).mpr hj),indicator_of_mem hj,h]
  · rw [indicator_of_notMem (mt (label_neg G K j).mp hj),indicator_of_notMem hj,barPath_zero]

omit [IsProbabilityMeasure (density φ)] in
theorem trim_even (h : ∀ j, EvenPotential (N j)) (j : ℤ) :
    EvenPotential ((labels G K).indicator N j) := by
  by_cases hj : j ∈ labels G K
  · rw [indicator_of_mem hj]
    exact h _
  rw [indicator_of_notMem hj]
  intro t y _
  simp [value,rep_zero]

omit [IsProbabilityMeasure (density φ)] in
theorem boundary_projected (hsub : ∀ k X Y, F k (X-Y) = F k X - F k Y) :
    boundary G F ((labels G K).indicator N) = startCoeffs (projected G K F N) := by
  funext j
  rw [boundary,startCoeffs,projected_eq G K F N hsub]

end GsqgSingular.WeightedStep


/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.LateProfileSeed

@[expose] public section

/-!
# Joining data from the finite sequence of primitive corrections

The exponent of q in the terminal comparison is fixed before taking
the scale large. There is no dependence on the number of corrections.
The slow graph enters only up to order m+1.
-/

noncomputable section
open Set Filter Real
open scoped ContDiff NNReal
namespace GsqgSingular.LateProfile.Initial
open GraphLevel GraphLevel.Estimates StripTimes
open Primitive (graph Reflected Localized HorizontalPeriod)
open Horizontal.Capped (Grid)
open LateGraph (eta)

variable {e A B c : ℝ} {φ : ℝ → ℝ}

/-- In this estimate the regularity input uses two more primitive
derivatives and one more graph derivative than the desired scalar jet. -/
theorem trace_budget (he : 0 < e) (hA : 0 ≤ A) (m : ℕ) :
    ∀ᶠ l : ℝ in atTop,
    ∀ {G : Grid} {P Δ L t re : ℝ} {N : ℕ}
      {u v : ℕ → Event → ℝ} {F R R' : Field} {b : Event → ℝ},
      P = G.period/2 → 1 ≤ Δ → Primitive.radius Δ N < P →
      0 ≤ re → |L| ≤ q l ^ A →
      Bounded (domain e) (m+2) (q l ^ A * re) F →
      (∀ i < N, Bounded (domain e) (m+2) (q l ^ A * re * (1/2:ℝ)^i) (slice (v i) t)) →
      (∀ x, ∀ y ∈ bands e,
        u 0 ((t,x),y) = eta G Δ 0 x * F (x,y) + R (x,y)) →
      (∀ i < N, ∀ x, ∀ y ∈ bands e, u (i+1) ((t,x),y) =
        u i ((t,x),y) + eta G Δ (i+1) x * v i ((t,x),y)) →
      (∀ x, ∀ y ∈ bands e, HasDerivAt (fun s => R (s,y)) (R' (x,y)) x) →
      Bounded (domain e) (m+1) (q l ^ A * re) R' →
      Bounded (domain e) (m+1) (q l ^ exponent A (m+1) * re)
        (rescale (graph b (u N)) t L - rescale b t L) := by
  obtain ⟨K,hK,hcut⟩ := Window.cutoff_bound (m+2)
  have hK' := zero_le_one.trans hK
  filter_upwards [physical_budget he hA hK' (m+1)] with l hp
  intro G P Δ L t re N u v F R R' b hP hΔ hr hre hL hF hv h₀ hu hR hR'
  have hη (i : ℕ) (hi : i ≤ N) :
      Bounded (domain e) (m+2) K (fun z => eta G Δ i z.1) := by
    have hh := (Primitive.radius_mono (zero_lt_one.trans_le hΔ) hi).trans_lt (hr.trans_eq hP)
    obtain ⟨hs,hb⟩ := hcut hΔ hh
    exact Window.horizontal_bound he hs hb
  exact hp re L hre hL _ b t
    (graph_trace he (mul_nonneg (Real.rpow_pos_of_pos (q_pos l) A).le hre) hK'
      hη hF hv h₀ hu hR hR' b)

def joiningExponent (A : ℝ) (m : ℕ) := 1 + exponent A (m+1)

theorem joining (h : Band.Bump e φ) (he : 0 < e) (he' : e ≤ 1/10)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hc : 0 < c) {V : ℝ} (m : ℕ)
    (hV : joiningExponent A m ≤ V) :
    ∃ G₁ : ℝ≥0, ∀ᶠ l : ℝ in atTop,
    ∀ {I : Set ℝ} {G : Grid} {P Δ L R t re : ℝ} {N : ℕ} {lam : ℝ → ℝ}
      {u v : ℕ → Event → ℝ} {F D D' : Field} {b : Event → ℝ},
      let Z := graph b (u N)
      let g := scalarPath (signedDensity φ) lam (Plane.copy P Z b) t
      let g₀ := scalarPath (signedDensity φ) lam b t
      P = G.period/2 → 1 ≤ Δ → Primitive.edge Δ N < P →
      0 < L → L ≤ lam t → Primitive.radius Δ N < L*R → 0 ≤ R →
      0 ≤ re → re ≤ exp (-c*nextScale l) → |lam t| ≤ q l ^ A →
      UniqueDiffOn ℝ I → t ∈ I →
      Admissible e I (signedDensity φ) Z → Admissible e I (signedDensity φ) b →
      Thin e Z t → Thin e b t →
      (∀ s ∈ I, ∀ x, ∀ y ∈ bands e, b ((s,-x),-y) = -b ((s,x),y)) →
      Bounded (domain e) (m+1) B (rescale b t (lam t)) →
      (∀ s ∈ I, Localized P (Primitive.radius Δ 0) (slice (u 0) s) e) →
      (∀ s ∈ I, Reflected e s (u 0)) →
      (∀ s ∈ I, HorizontalPeriod P (u 0) s e) →
      (∀ i < N, ∀ s ∈ I, Reflected e s (v i)) →
      (∀ i < N, ∀ s ∈ I, HorizontalPeriod P (v i) s e) →
      (∀ i < N, ∀ s ∈ I, ∀ x, ∀ y ∈ bands e, u (i+1) ((s,x),y) =
        u i ((s,x),y) + eta G Δ (i+1) x * v i ((s,x),y)) →
      Bounded (domain e) (m+2) (q l ^ A * re) F →
      (∀ i < N, Bounded (domain e) (m+2) (q l ^ A * re * (1/2:ℝ)^i) (slice (v i) t)) →
      (∀ x, ∀ y ∈ bands e,
        u 0 ((t,x),y) = eta G Δ 0 x * F (x,y) + D (x,y)) →
      (∀ x, ∀ y ∈ bands e, HasDerivAt (fun s => D (s,y)) (D' (x,y)) x) →
      Bounded (domain e) (m+1) (q l ^ A * re) D' →
      ContDiff ℝ (m+1:ℕ) g ∧ (∀ x, ‖fderiv ℝ g x‖ ≤ G₁) ∧
      GlobalEnergy.SupBound 1 1 g G₁ ∧ (∀ x, g x ∈ Icc (0:ℝ) 1) ∧ Function.Even g ∧
      (∀ x, |x.2| ≤ 86/100 → g x = 1) ∧ (∀ x, 114/100 ≤ |x.2| → g x = 0) ∧
      g 0 = 1 ∧ (∀ x, R < |x.1| → g x = g₀ x) ∧
      EarlyEnergy.Localized m R (q l ^ V * exp (-c*nextScale l)) (g-g₀) := by
  obtain ⟨C,hjoin⟩ := from_gap h he he' hB hc (exponent A (m+1)) m
  refine ⟨C,?_⟩
  filter_upwards [hjoin,trace_budget he hA m] with l hj hgap
  intro I G P Δ L R t re N lam u v F D D' b Z g g₀ hP hΔ hr hL hl hR hR₀ hre hre' hfreq
    hi ht H Hb hz hb hb' hbreg h₀ hu hu' hv hv' hstep hF hV' hinit hD hD'
  have hΔp := zero_lt_one.trans_le hΔ
  have hsize := (Primitive.radius_le_edge hΔp N).trans_lt hr
  obtain ⟨_,hover,hodd⟩ :=
    Primitive.symmetry_support hP hΔp hr h₀ hu hu' hv hv' hb' hstep
  have hphysical := hgap (b := b) hP hΔ hsize hre hfreq hF hV' hinit
    (fun i h => hstep i h _ ht) hD hD'
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀⟩ := hj
    (lam := lam) H Hb hover hsize hi ht hL hl hR hR₀ hz hb (hodd t ht) (hb' t ht)
    hbreg hre hre' hphysical
  have hcmp := mul_le_mul (Real.rpow_le_rpow_of_exponent_le (q_ge_one l) hV)
    hre' hre (Real.rpow_pos_of_pos (q_pos l) V).le
  exact ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,
    ⟨⟨h₁₀.reg,h₁₀.nonneg.trans hcmp,fun w hw x => (h₁₀.bound w hw x).trans hcmp⟩,
      h₁₀.width,h₁₀.support⟩⟩

end GsqgSingular.LateProfile.Initial

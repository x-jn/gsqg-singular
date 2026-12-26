/- Jianuo Xu, CC BY 4.0. -/
module

public import GsqgSingular.EarlyEnergyOrders
public import GsqgSingular.LateProfileTraces

@[expose] public section

/-!
# Joining the finite late graph at every required order

The trace is the central copy of the last graph in the primitive
iteration. The half-period, support margin and exponential size
are those of this actual iteration. All order thresholds precede
the finite number of corrections and the choice of the time interval.
The graph time and the physical joining time need not coincide.
-/

noncomputable section
open Set Filter Real
open scoped ContDiff NNReal
namespace GsqgSingular.EarlyEnergy.Stream.Joining
open GraphLevel GraphLevel.Estimates StripTimes
open LateProfile (Thin)
open LateProfile.Primitive (graph Reflected HorizontalPeriod)
open LateProfile.Initial (joiningExponent)
open Horizontal.Capped (Grid)
open LateGraph (eta)

variable {e A B l : ℝ} {φ : ℝ → ℝ}

def Provides (p : Tuning) (e A B l : ℝ) (φ : ℝ → ℝ) : Prop :=
  ∀ {I : Set ℝ} {G : Grid} {P Δ L t re : ℝ} {N : ℕ} {lam : ℝ → ℝ}
      {u v : ℕ → Event → ℝ} {F D D' : Field} {b : Event → ℝ},
    let Z := graph b (u N)
    let g := scalarPath (signedDensity φ) lam (LateProfile.Plane.copy P Z b) t
    let g₀ := scalarPath (signedDensity φ) lam b t
    P = G.period/2 → 1 ≤ Δ → LateProfile.Primitive.edge Δ N < P →
    0 < L → L ≤ lam t → LateProfile.Primitive.radius Δ N < L*p.R l →
    0 ≤ re → re ≤ exp (-p.c*nextScale l) → |lam t| ≤ q l ^ A →
    UniqueDiffOn ℝ I → t ∈ I →
    Admissible e I (signedDensity φ) Z → Admissible e I (signedDensity φ) b →
    Thin e Z t → Thin e b t →
    (∀ s ∈ I, ∀ x, ∀ y ∈ bands e, b ((s,-x),-y) = -b ((s,x),y)) →
    Bounded (domain e) (p.m+1) B (rescale b t (lam t)) →
    (∀ s ∈ I, LateProfile.Primitive.Localized P (LateProfile.Primitive.radius Δ 0)
      (slice (u 0) s) e) →
    (∀ s ∈ I, Reflected e s (u 0)) →
    (∀ s ∈ I, HorizontalPeriod P (u 0) s e) →
    (∀ i < N, ∀ s ∈ I, Reflected e s (v i)) →
    (∀ i < N, ∀ s ∈ I, HorizontalPeriod P (v i) s e) →
    (∀ i < N, ∀ s ∈ I, ∀ x, ∀ y ∈ bands e, u (i+1) ((s,x),y) =
      u i ((s,x),y) + eta G Δ (i+1) x * v i ((s,x),y)) →
    Bounded (domain e) (p.m+2) (q l ^ A * re) F →
    (∀ i < N, Bounded (domain e) (p.m+2) (q l ^ A * re * (1/2:ℝ)^i) (slice (v i) t)) →
    (∀ x, ∀ y ∈ bands e, u 0 ((t,x),y) = eta G Δ 0 x * F (x,y) + D (x,y)) →
    (∀ x, ∀ y ∈ bands e, HasDerivAt (fun s => D (s,y)) (D' (x,y)) x) →
    Bounded (domain e) (p.m+1) (q l ^ A * re) D' →
    ∀ (S : ℝ) (Wb : Path), g₀ = Wb S → Stream.Joining p l S Wb g

theorem late (p : Tuning) (h : Band.Bump e φ) (he : 0 < e) (he' : e ≤ 1/10)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hV : joiningExponent A p.m ≤ p.V) :
    ∀ᶠ l : ℝ in atTop, Provides p e A B l φ := by
  obtain ⟨G₁,hj⟩ := LateProfile.Initial.joining h he he' hA hB p.decay p.m hV
  filter_upwards [hj] with l ht
  intro I G P Δ L t re N lam u v F D D' b Z g g₀ hP hΔ hed hL hl hR hre hre' hf
    hi hti hZ hb hz hb' heven hreg hu hu' hper hv hv' hstep hF hV' h₀ hD hD' S Wb hw
  have htr : Trace p.m (p.R l) (q l ^ p.V * exp (-p.c*nextScale l)) G₁ g g₀ :=
    ht (I := I) (G := G) (P := P) (Δ := Δ) (L := L) (R := p.R l)
      (t := t) (re := re) (N := N) (lam := lam) (u := u) (v := v)
      (F := F) (D := D) (D' := D') (b := b) hP hΔ hed hL hl hR (p.R₀ l)
      hre hre' hf hi hti hZ hb hz hb' heven hreg hu hu' hper hv hv' hstep hF
      hV' h₀ hD hD'
  exact trace_at htr le_rfl hw

theorem thresholds (a : Parameters) (h : Band.Bump e φ) (he : 0 < e) (he' : e ≤ 1/10)
    (A B D V r : ℕ → ℝ)
    (hA : ∀ i, 0 ≤ A i) (hB : ∀ i, 0 ≤ B i)
    (hV : ∀ i, joiningExponent (A i) (order i) ≤ V i) :
    ∃ u : ℕ → ℝ, Monotone u ∧ (∀ i, r i ≤ u i) ∧
      ∀ i l, u i ≤ l →
        Provides ((a.adjust (D i) (V i)).tune i) e (A i) (B i) l φ :=
  order_thresholds (fun i => late ((a.adjust (D i) (V i)).tune i)
    h he he' (hA i) (hB i) ((hV i).trans (le_max_right _ _))) r

end GsqgSingular.EarlyEnergy.Stream.Joining

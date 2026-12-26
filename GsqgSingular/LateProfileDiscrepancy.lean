/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.LateProfileRow
public import GsqgSingular.LateProfileSource
public import GsqgSingular.LateProfileAssembly
public import GsqgSingular.LateProfileCutoff

@[expose] public section

/-!
# Material error of the physical finite iteration

The data consist of actual lattice paths, the row update, and two
identities of the nonlinear potential on the closed central cell.
The estimate is uniform over all clocks and selections satisfying
the linear equations and source budget.
-/

noncomputable section
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1900000
set_option maxRecDepth 6000
open Set Filter MeasureTheory
open scoped ENNReal ContDiff
namespace GsqgSingular.LateProfile.Lattice
open Horizontal Horizontal.Capped
open LateGraph LateIteration
open scoped LateGraph.Moving
open GraphLevel (Event bands slice signedDensity scalarPath)
open GraphLevel.Estimates (Bounded domain rescale)
open PacketBudget (radius mass rounds cap)
open StripTimes (q)
open Primitive (graph Localized)

variable {K Δ e : ℝ} {G : Grid} {P : Moving} {m : ℕ} {hK : 0 ≤ K}

def displaced (S : Scheme P G (VerticalJet.domain e) m hK Δ)
    (r : Row P G K (VerticalJet.domain e) m)
    (σ : ℝ → ℝ) (b : Event → ℝ) (i : ℕ) :=
  graph b (sheet σ (S.run r i).u)

def linearTerm (S : Scheme P G (VerticalJet.domain e) m hK Δ)
    (r : Row P G K (VerticalJet.domain e) m) (s : P.Time) (i : ℕ) :=
  Capped.field (S.full.act G K (S.X (S.run r i).f)) s

def ExactSource (S : Scheme P G (VerticalJet.domain e) m hK Δ)
    (r : Row P G K (VerticalJet.domain e) m)
    (σ ν : ℝ → ℝ) (b : Event → ℝ) (N : ℕ)
    (t : ℝ) (s : P.Time) (κ : ℝ → ℝ → ℝ)
    (p : ℝ → ℝ) (l β : ℝ) (Ψ Ψb : Field) : Prop :=
  let Z := fun i => slice (displaced S r σ b i) t
  let F := fun i => Capped.field (S.run r i).f s
  let D := slice (rate σ ν (S.run r 0).d) t
  (∀ x, |x| ≤ G.period/2 → ∀ y ∈ bands e,
    F 0 (x,y) = Primitive.error κ p l (ν t) β (Z 0) (slice b t) Ψ Ψb D (x,y)) ∧
  ∀ i < N, ∀ x, |x| ≤ G.period/2 → ∀ y ∈ bands e,
    F (i+1) (x,y) = Primitive.source κ p l (ν t) β (Z (i+1)) (slice b t) Ψ Ψb (x,y) -
      Primitive.source κ p l (ν t) β (Z i) (slice b t) Ψ Ψb (x,y) -
      eta G Δ (i+1) x * linearTerm S r s i (x,y)

/-- The compact physical perturbation and the vanishing of both tails.
The identity for all orders is local equality to zero. It does not
presuppose extra regularity away from this exterior region. -/
def CompactTail (I : Set ℝ) (R : ℝ) (W Wb : Path) (t : ℝ) : Prop :=
  (∀ z, (W t-Wb t) z ≠ 0 → ‖z‖ ≤ R) ∧
  ∀ k : ℕ, ∀ z : Point, R ≤ |z.1| →
    iteratedFDeriv ℝ k ((W-Wb) t) z = 0 ∧
    iteratedFDeriv ℝ k (fun x => derivWithin (fun s => (W-Wb) s x) I t) z = 0

theorem active_error {k : ℕ} {α H M c ρ A B : ℝ} {φ : ℝ → ℝ}
    (ha : 1 < α) (hu : α < 2) (hH : 0 ≤ H) (hM : 0 < M)
    (hc : 0 < c) (hρ : 0 < ρ) (hφ : Band.Bump e φ)
    (he : 0 < e) (he' : e ≤ 1/10) (hA : 0 < A) (hB : 0 ≤ B)
    (E : ℝ) (hm : k+1 ≤ m) :
    ∀ᶠ l : ℝ in atTop,
    ∀ {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
      {P : Moving} {G : Grid} {t a T χ β F c₀ : ℝ}
      {b : Event → ℝ} {ν σ lam : ℝ → ℝ}
      {O : Point → Point} {Ψb ϑ : Field}
      {s : P.Time} {hK : 0 ≤ cap M l}
      (Y : Observation (VerticalJet.domain e) m V)
      (S : Scheme P G (VerticalJet.domain e) m hK (radius α 30 l))
      (r : Row P G (cap M l) (VerticalJet.domain e) m),
      let I := Icc a T
      let N := rounds (mass M l)
      let Δ := radius α 30 l
      let d := radius α 20 l
      let p := signedDensity φ
      let Z := displaced S r σ b N
      let W := scalarPath p lam (Plane.copy (G.period/2) Z b)
      let κ := EarlyKernel.Gd α d
      let Ψ := Forcing.stream α d Ψb ϑ
      let err := defect I (ν t) (O + PreparedYoung.velocity α d ϑ)
        (EarlyKernel.Kd α d (W t)) W t
      halfPeriod H l ≤ G.period/2 →
      a < T → t ∈ I → ν t ≠ 0 → |ν t| ≤ q l ^ A → |lam t| ≤ q l ^ A →
      (∀ j ∈ I, c ≤ lam j) → ContDiffOn ℝ 1 lam I →
      HasDerivWithinAt lam (-2*χ*lam t) I t →
      Integrable ϑ → PreparedYoung.confined (q l ^ E) ϑ →
      (∀ z : Point, 3/4 < |z.2| → |z.2| < 5/4 → DifferentiableAt ℝ Ψb z) →
      (∀ z : Point, 3/4 < |z.2| → |z.2| < 5/4 →
        O z = (2*χ*z.1 + β*z.2,0) + Synthesis.rotatedGradient Ψb z) →
      GraphLevel.Admissible e I p Z → GraphLevel.Admissible e I p b →
      (∀ j ∈ I, Thin e Z j) → (∀ j ∈ I, Thin e b j) →
      Bounded (domain e) (k+2) B (rescale Z t (lam t)) →
      Bounded (domain e) (k+2) B (rescale b t (lam t)) →
      GraphLevel.GraphEquation I e κ p lam b t (ν t) β Ψb →
      MapsTo σ I (Icc P.a 0) → s.val = σ t →
      (∀ j ∈ I, HasDerivWithinAt σ (ν j) I j) → ContinuousOn ν I →
      S.scale.lam s = lam t → ρ ≤ P.base → P.r₀ ≤ 1 →
      2^m * P.workCost m ≤ q l ^ A →
      (∀ j ∈ I, Localized (G.period/2) (Primitive.radius Δ 0) (slice (sheet σ r.u) j) e) →
      (∀ i < N, CutBound G Δ (i+1) m (cap M l) P.base F c₀) →
      (∀ i ≤ N, (S.run r i).Derivatives) →
      (∀ i < N, ∀ j, P.TimeDeriv (coeff (S.V (S.run r i).f) j)
        (coeff (S.rhs (S.run r i).f) j)) →
      (∀ i ≤ N, P.Y Y (S.run r i).f ≤ (1/2:ℝ)^i) →
      ExactSource S r σ ν b N t s κ p (lam t) β Ψ Ψb →
      ContDiff ℝ k err ∧ GlobalEnergy.SupBound 1 k err (Real.exp (-2000*mass M l)) ∧
        CompactTail I (radius α 40 l) W (scalarPath p lam b) t := by
  filter_upwards [assemble ha hu hH hM hc hρ hφ he he' hA.le hB E k m hm,
    Window.cutoff_data ha hu hH hM.le hA he m] with l h hcut
  intro V _ _ P G t a T χ β F c₀ b ν σ lam O Ψb ϑ s hK Y S r I N Δ d p Z W κ Ψ err
    hp haT ht hν hν' hL hl hl' hdl hϑ hϑ' hΨ hO hZ hb hThin hthin hZ₈ hb₈ heq
    hs hs' hσ hv hscale hbase hr hcost h₀ hη hd hD hy hsource
  obtain ⟨hη₀,hη₁,hηB⟩ := hcut (G := G) (Δ := Δ) (N := N) rfl rfl hp rfl
  have hclock : ContinuousOn σ I := fun j hj => (hσ j hj).continuousWithinAt
  have hm₀ : 0 < m := by omega
  have hh : s = ⟨σ t,hs ht⟩ := Subtype.ext hs'
  subst s
  let v : P.Time := ⟨σ t,hs ht⟩
  have hρ' : ρ/2 ≤ P.W.ρ v :=
    (div_le_div_of_nonneg_right hbase (by norm_num : (0:ℝ) ≤ 2)).trans (P.radius_bounds v).1
  have hbnd (i : ℕ) (hi : i ≤ N) :
      2^m * P.W.w v * ‖(S.run r i).f‖ ≤ q l ^ A * (1/2:ℝ)^i := by
    exact geometric_weight (A := 1) (O := Y) (X := (S.run r i).f) v hr hcost
      ((hy i hi).trans_eq (mul_one _).symm) le_rfl
  have hw := h (T := P.Time) (N := N) (Δ := Δ) (d := d) (R := radius α 40 l)
    (P := G.period/2) (a := a) (j := T) (t := t) (ν := ν t) (χ := χ) (β := β)
    (η := eta G Δ) (u := fun i => sheet σ (S.run r i).u)
    (v := fun i => sheet σ (S.V (S.run r i).f))
    (D := fun i => rate σ ν (S.run r i).d) (b := b)
    (F := fun i => Capped.field (S.run r i).f v) (L := linearTerm S r v)
    (J := fun i => Capped.field (Lattice.low (cap M l) (S.run r i).f) v)
    (Ψb := Ψb) (ϑ := ϑ) (O := O) (lam := lam)
    (G := G) (V := P.W) (τ := v) (X := fun i => (S.run r i).f)
    rfl rfl rfl rfl hp haT ht hν hν' hL hl hl' hdl hϑ hϑ' hΨ hO
    hZ hb hThin hthin hZ₈ hb₈ heq hη₀ hη₁ h₀
    (fun _ _ j hj => period σ _ (hs hj))
    (fun i hi j hj x y _ => step S r σ (hs hj) (hη i hi) x y)
    (fun i hi x _ hz j hj => step_time S r σ i hj hs (hσ j hj) (hd i hi) x hz)
    (fun i hi x _ hz => selected_time S r σ i ht hs (hσ t ht) hscale (hD i hi) x hz)
    hsource.1 hsource.2
    (fun _ hz j hj => physical_ux _ hm₀ (hs hj) hz)
    (fun _ hz j hj x =>
      (physical_dx _ (n := 0) hm₀ (hs hj) ν x hz).differentiableAt)
    (fun _ hz => rate_continuous _ hs hclock hv hz)
    (fun _ hz => rate_derivative_continuous _ hm₀ hs hclock hv hz)
    rfl hρ' hbnd (fun _ _ => realizes_field _ _) (fun _ _ => realizes_field _ _) hηB
  exact ⟨hw.1,hw.2.2⟩

end GsqgSingular.LateProfile.Lattice

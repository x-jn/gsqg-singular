/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.BandSmoothSum

@[expose] public section

/-!
# Matrix version of the sharp iteration bound

Each entry of each factor has its own frequency, sign (for the upper
kernels), and vertical multiplier. The constants depend on the number
of factors, matrix size, derivative order, profile, exponent and the
sequence of uniform jet bounds. The initial vector norm is the maximum
of the separate weighted L² norms.
-/

noncomputable section
open Set MeasureTheory Filter Real
namespace GsqgSingular.Band
open Horizontal Horizontal.VerticalJet Hyperplane Smooth.Paths

abbrev GraphEntry := ℝ × (ℝ → ℂ)
abbrev UpperEntry := ℝ × ℝ × (ℝ → ℂ)

def graphFactor (q : ℝ) (v : GraphEntry) (t z : ℝ) :=
  (G q v.1 |t-z|:ℂ) * (Real.sign z:ℂ)

def upperFactor (q : ℝ) (v : UpperEntry) (t z : ℝ) :=
  (kernel q v.1 (1+v.2.1) (t,z):ℂ)

variable {ν : Measure ℝ} {ε q R : ℝ} {φ : ℝ → ℝ} {d m n : ℕ}

abbrev graphProduct (ν : Measure ℝ) (q : ℝ) (a : ℕ → Fin d → Fin d → GraphEntry) :=
  product (both ν) (graphFactor q) Prod.snd a

abbrev upperProduct (ν : Measure ℝ) (q : ℝ) (a : ℕ → Fin d → Fin d → UpperEntry) :=
  product ν (upperFactor q) (fun v => v.2.2) a

theorem single_graph (φ : ℝ → ℝ) (q : ℝ) (b : ℕ → GraphEntry) (x : ℝ → ℂ) (n : ℕ) :
    single (both (density φ)) (graphFactor q) Prod.snd b x n =
    graphChain φ Prod.snd q b (fun i => (b i).1) x n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [single,ih,graphChain]; rfl

theorem single_upper (ν : Measure ℝ) (q : ℝ) (b : ℕ → UpperEntry) (x : ℝ → ℂ)
    {δ : ℕ → ℝ} (hδ : ∀ i < n, δ i = (b i).2.1) :
    single ν (upperFactor q) (fun v => v.2.2) b x n =
    signedChain ν (fun v => v.2.2) q b (fun i => (b i).1) δ x n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [single,ih (fun i e => hδ i (Nat.lt_succ_of_lt e)),signedChain,hδ n (Nat.lt_succ_self _)]
    rfl

theorem sharp_graph_matrix (s : Scales q R ε) (h : Bump ε φ) (A : ℕ → ℝ)
    (d : ℕ) (hn : (m:ℝ)+1/2 < n*(1-q)) :
    ∃ D > 0, ∀ (a : ℕ → Fin d → Fin d → GraphEntry),
      (∀ l < n, ∀ i j, 0 ≤ (a l i j).1 ∧ UniformJets ε A (a l i j).2) →
      ∀ f : Fin d → FullGraph (density φ),
      (∀ l < n, ∀ i j, ∀ᵐ t ∂both (density φ), Integrable
        (graphRow q (a l i j).1 (graphProduct (density φ) q a (fun i => f i) l j) t)
          (both (density φ))) ∧
      ∀ i, ∃ v : Jet (domain ε) m, ‖v‖ ≤ D * ‖f‖ ∧
        graphProduct (density φ) q a (fun i => f i) n i =ᵐ[both (density φ)] value 0 v := by
  obtain ⟨C,hC,hg⟩ := sharp_graph_jets (P := GraphEntry) s h A hn
  refine sum_jets (E := domain ε) (m := m) (ν := both (density φ))
    (K := graphFactor q) (M := Prod.snd) (n := n)
    (G := fun v => 0 ≤ v.1 ∧ UniformJets ε A v.2) hC d ?_
  intro b hb x
  obtain ⟨hi,v,hv,he⟩ := hg Prod.snd b (fun i => (b i).1)
    (fun i e => (hb i e).2) (fun i e => (hb i e).1) x
  refine ⟨?_,v,hv,?_⟩
  · intro l hl
    simp_rw [single_graph]
    exact (h.graph_ae s.thin).mpr ((hi l hl).mono fun _ hz _ => hz)
  rw [single_graph]
  exact he

theorem sharp_T_matrix (s : Scales q R ε) (h : Bump ε φ) (A : ℕ → ℝ)
    (d : ℕ) (hn : (m:ℝ)+1/2 < n*(1-q)) :
    ∃ D > 0, ∀ (a : ℕ → Fin d → Fin d → UpperEntry),
      (∀ l < n, ∀ i j, 0 ≤ (a l i j).1 ∧ |(a l i j).2.1| = 1 ∧
        UniformUpper ε A (a l i j).2.2) → ∀ f : Fin d → Lp ℂ 2 (density φ),
      (∀ l < n, ∀ i j, ∀ᵐ t ∂density φ, Integrable
        (signedRow q (a l i j).1 (a l i j).2.1
          (upperProduct (density φ) q a (fun i => f i) l j) t) (density φ)) ∧
      ∀ i, ∃ v : UpperJet ε m, ‖v‖ ≤ D * ‖f‖ ∧
        upperProduct (density φ) q a (fun i => f i) n i =ᵐ[density φ] value 0 v := by
  obtain ⟨C,hC,hg⟩ := sharp_T_jets (P := UpperEntry) s h A hn
  refine sum_jets (E := I ε) (m := m) (ν := density φ)
    (K := upperFactor q) (M := fun v => v.2.2) (n := n)
    (G := fun v => 0 ≤ v.1 ∧ |v.2.1| = 1 ∧ UniformUpper ε A v.2.2) hC d ?_
  intro b hb x
  let δ := fun i => if i < n then (b i).2.1 else (1:ℝ)
  have hδ (i : ℕ) : |δ i| = 1 := by
    by_cases hi : i < n
    · simpa only [δ,ite_eq_left hi] using (hb i hi).2.1
    simp [δ,hi]
  obtain ⟨hi,v,hv,he⟩ := hg (fun v => v.2.2) b (fun i => (b i).1) δ
    (fun i e => (hb i e).2.2) (fun i e => (hb i e).1) hδ x
  have hh (i : ℕ) (e : i < n) : δ i = (b i).2.1 := ite_eq_left e
  refine ⟨?_,v,hv,?_⟩
  · intro l hl
    simp_rw [single_upper _ _ b x (δ := δ) (n := l) (fun i e => hh i (e.trans hl))]
    have ht := hi l hl
    rw [hh l hl] at ht
    exact ht
  rw [single_upper _ _ b x hh]
  exact he

end GsqgSingular.Band

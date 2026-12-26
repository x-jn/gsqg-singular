/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.Horizontal.LatticeMeasure
public import GsqgSingular.Horizontal.LatticePeriod
public import GsqgSingular.GraphLevelErrorDifference

@[expose] public section

/-!
# Physical meaning of the capped lattice operators

The full analytic graph increment and the periodic correction are
identified at every point on both bands by absolute inversion of the
entire tuple expansion. Constants cancel when two graphs are compared.
-/

noncomputable section
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1000000
open Set MeasureTheory
open scoped ENNReal
namespace GsqgSingular.Horizontal.Capped
open VerticalJet

variable {T : Type*} [TopologicalSpace T] [CompactSpace T]
    {G : Grid} {K : ℝ≥0∞} {W : Weights T} {m : ℕ} {ε a b : ℝ}
    {u : Space G K W (domain ε) m} {q : ℝ → ℝ} {t : T} {f : Field}

/-- Agreement only on the bands is needed. -/
def Represents (u : Space G K W (domain ε) m) (t : T) (f : Field) :=
  ∀ x : Point, x.2 ∈ domain ε → value 0 (synth G K W (domain ε) m x.1 t u) x.2 = (f x : ℂ)

theorem Represents.spectral (h : Represents u t f) :
    GraphKernel.Represents G.measure (spectrum u t) f := by
  intro x hx
  rw [synth_spectrum]
  exact h x hx

/-- A bounded observation of a degree series. -/
def observe (G : Grid) (K : ℝ≥0∞) (W : Weights T) (m : ℕ) (t : T)
    (x : ℝ) (y : domain ε) : Space G K W (domain ε) m →L[ℂ] ℂ :=
  (coordCLM (domain ε) m 0 y).comp (synth G K W (domain ε) m x t)

theorem Expansion.physical (F : Expansion G W (domain ε) m b a)
    (hu : a * ‖u‖ < 1) (t : T) (x : ℝ) (y : domain ε)
    (d : ∀ n : ℕ, (Fin (n+1) → ℝ) → ℂ)
    (hd : ∀ n, Integrable (d n) (GraphKernel.frequencies (Fin (n+1)) G.measure))
    (hs : ∀ n k, phase G (∑ i, k i) x * coord (domain ε) m 0
      ((F.family n).symbol k (paths (fun _ => u) k) t) y =
      d n (fun i => G.freq (k i)))
    {z : ℂ} (hz : HasSum (fun n => ∫ k, d n k ∂GraphKernel.frequencies (Fin (n+1)) G.measure) z) :
    observe G K W m t x y ((F.series K).sum u) = z := by
  have he (n : ℕ) : observe G K W m t x y ((F.family n).operator K (fun _ => u)) =
      ∫ k, d n k ∂GraphKernel.frequencies (Fin (n+1)) G.measure := by
    have h := (coordCLM (domain ε) m 0 y).hasSum
      ((F.family n).synthesis (K := K) (fun _ => u) x t)
    simp only [map_smul, smul_eq_mul] at h
    simp only [coordCLM_apply, hs] at h
    exact h.unique (G.tuples (hd n))
  have h := (observe G K W m t x y).hasSum (F.hasSum hu)
  simp only [he] at h
  exact h.unique hz

theorem profile (D : KernelData ε m) (hq : D.q = fun y => (q y : ℂ)) :
    Continuous q ∧ (∀ y, |q y| ≤ D.Q) ∧ (∀ y ∉ domain ε, q y = 0) := by
  have h₀ := D.weight.profile (Nat.zero_le m)
  rw [iteratedDeriv_zero, hq] at h₀
  exact ⟨by simpa [Function.comp_def] using (Complex.continuous_re.comp h₀.continuous),
    by simpa using h₀.bound, fun y hy => Complex.ofReal_eq_zero.mp (h₀.support y hy)⟩

theorem small_mass (hw : ∀ t, W.w t ≤ 1) (hu : ‖u‖ ≤ 1/32) (t : T) :
    GraphKernel.mass G.measure (W.ω t) (spectrum u t) ≤ 1/32 :=
  (mass_le u t).trans ((mul_le_of_le_one_left (norm_nonneg _) (hw t)).trans hu)

variable [FirstCountableTopology T]

theorem graph_physical (D : KernelData ε m) (hq : D.q = fun y => (q y : ℂ))
    {κ : ℝ → ℝ → ℝ} (hκ : GraphKernel.Agrees κ D.α D.c D.χ)
    (hw : ∀ t, W.w t ≤ 1) (hu : ‖u‖ ≤ 1/32) (hf : Measurable f)
    (hrep : Represents u t f) (x : Point) (hx : x.2 ∈ domain ε) :
    observe G K W m t x.1 ⟨x.2,hx⟩ (((graph G W D hw).series K).sum u) =
      ((GraphLevel.graphPotential κ (W.ω t) q f x -
        GraphLevel.graphPotential κ (W.ω t) q 0 x : ℝ) : ℂ) := by
  obtain ⟨hq',hb,hs⟩ := profile D hq
  obtain ⟨hi,_,he,_⟩ := GraphKernel.synthesis D.ha D.hb D.hc hκ D.cutoff D.bound
    hq' hb hs (data u t) (W.ω_pos t).le D.order D.upper hx hf hrep.spectral (small_mass hw hu t)
  refine (graph G W D hw).physical (by linarith : 8 * ‖u‖ < 1) t x.1 ⟨x.2,hx⟩ _ hi ?_ he
  intro n k
  simp only [GraphKernel.diagonal, GraphKernel.spectral, spectrum_freq, Grid.freq_sum, phase, ← hq]
  exact congrArg (GraphKernel.phase _ * ·)
    ((D.tuple (W.ω_pos t).le (fun i => G.freq (k i))
      (fun i => coeff u (k i) t)).output_apply ⟨x.2,hx⟩)

open GraphLevel

theorem correction_physical (D : ErrorMode.Family ε m) (hq : D.q = fun y => (q y : ℂ))
    (hw : ∀ t, W.w t ≤ 1) (hu : ‖u‖ ≤ 1/32) (hf : Measurable f)
    (hrep : Represents u t f) (x : Point) (hx : x.2 ∈ domain ε) :
    observe G K W m t x.1 ⟨x.2,hx⟩ (((correction G W D hw).series K).sum u) =
      ((ErrorMode.errorPotential D.α D.L D.δ (W.ω t) q f x -
        ErrorMode.errorPotential D.α D.L D.δ (W.ω t) q 0 x : ℝ) : ℂ) := by
  obtain ⟨hq',hb,hs⟩ := profile D.toKernelData hq
  obtain ⟨hi,_,he,_⟩ := ErrorMode.synthesis D.period hq' hb hs (data u t)
    (W.ω_pos t).le D.order D.upper hx hf hrep.spectral (small_mass hw hu t)
  refine (correction G W D hw).physical (by linarith : 8 * ‖u‖ < 1) t x.1 ⟨x.2,hx⟩ _ hi ?_ he
  intro n k
  simp only [ErrorMode.diagonal, ErrorMode.spectral, spectrum_freq, Grid.freq_sum, phase, ← hq]
  exact congrArg (GraphKernel.phase _ * ·)
    (ErrorMode.output_apply (D.tuple (W.ω_pos t).le (fun i => G.freq (k i))
      (fun i => coeff u (k i) t)) D.period ⟨x.2,hx⟩)

/-- The mean of the discrepancy can be deleted after evaluating the full
graphs. The same estimate holds for every projection of the result. -/
theorem correction_difference (D : ErrorMode.Family ε m) (hq : D.q = fun y => (q y : ℂ))
    (hw : ∀ t, W.w t ≤ 1) {v : Space G K W (domain ε) m}
    (hu : ‖u‖ ≤ 1/32) (hv : ‖v‖ ≤ 1/32) :
    let P := (correction G W D hw).series K
    let z := P.sum u - P.sum v
    (∀ (t : T) (f g : Field), Measurable f → Measurable g →
      Represents u t f → Represents v t g → ∀ (x : Point) (hx : x.2 ∈ domain ε),
      observe G K W m t x.1 ⟨x.2,hx⟩ z =
        ((ErrorMode.errorPotential D.α D.L D.δ (W.ω t) q f x -
          ErrorMode.errorPotential D.α D.L D.δ (W.ω t) q g x : ℝ) : ℂ)) ∧
    (∀ s : Set ℤ, ‖(project G K W s).map (domain ε) m z‖ ≤
      ErrorMode.Family.lipschitzCost m D.α D.Q (1/32) * D.L^(1-D.α) * ‖u-v‖) := by
  refine ⟨?_,fun s => periodic_difference D hw s (by norm_num) hu hv⟩
  intro t f g hf hg hfu hgv x hx
  rw [map_sub, correction_physical D hq hw hu hf hfu, correction_physical D hq hw hv hg hgv]
  simp only [Complex.ofReal_sub]
  ring

end GsqgSingular.Horizontal.Capped

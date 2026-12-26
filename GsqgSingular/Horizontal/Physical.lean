/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.Horizontal.GraphSeries
public import GsqgSingular.Horizontal.Evaluation
public import GsqgSingular.GraphKernelSynthesis

@[expose] public section

/-!
# Identification of the analytic map with the graph potential

The series converges in the path Banach space. Its synthesis at any
fixed point is the actual graph potential minus its background and
linear response, including for the Lebesgue convention.
-/

noncomputable section
open Set MeasureTheory
namespace GsqgSingular.Horizontal.KernelData
open VerticalJet StarProduct Weights

variable {T : Type*} [TopologicalSpace T] [CompactSpace T] [FirstCountableTopology T]
    {m : ℕ} {ε : ℝ} {μ : Measure ℝ} {D : KernelData ε m} {W : Weights T}

set_option synthInstance.maxHeartbeats 120000

variable {p : FormalMultilinearSeries ℂ (Strip W μ ε m) (Strip W μ ε m)}
    {u : Strip W μ ε m}

set_option maxHeartbeats 600000 in
theorem Represents.hasSum (h : D.Represents W μ p) (hu : 8*‖u‖ < 1) :
    HasSum (fun n : ℕ => p (n+2) (fun _ => u)) (p.sum u) := by
  have hs := p.hasSum (x := u) (by simpa using h.bounds.in_radius hu)
  simpa [Finset.sum_range_succ, h.zero, h.one] using (hasSum_nat_add_iff' 2).mpr hs

set_option maxHeartbeats 800000 in
theorem Represents.diagonal (h : D.Represents W μ p) (hu : 8*‖u‖ < 1)
    {q : ℝ → ℝ} (hq : D.q = fun y => (q y : ℂ)) (t : T) (x : Point)
    (hx : x.2 ∈ domain ε) :
    HasSum (fun n : ℕ =>
      ∫ k, GraphKernel.diagonal D.α D.c D.χ q (W.ω t) (atTime u t) x (n+1) k
        ∂GraphKernel.frequencies (Fin (n+2)) μ)
      (coord (domain ε) m 0 (synth μ (coeff (p.sum u)) x.1 t) ⟨x.2,hx⟩) := by
  let y : domain ε := ⟨x.2,hx⟩
  let L := (coordCLM (domain ε) m 0 y).comp (W.synthCLM μ (domain ε) m t x.1)
  have he (n : ℕ) : L (p (n+2) (fun _ => u)) =
      ∫ k, GraphKernel.diagonal D.α D.c D.χ q (W.ω t) (atTime u t) x (n+1) k
        ∂GraphKernel.frequencies (Fin (n+2)) μ := by
    refine (h.synthesis n (fun _ => u) t x.1 y).trans ?_
    rw [hq]
    rfl
  have hs := L.hasSum (h.hasSum hu)
  simp only [he] at hs
  exact hs

omit [FirstCountableTopology T] in
theorem atTime_data (u : Strip W μ ε m) (t : T) :
    GraphKernel.Data μ (W.ω t) (atTime u t) :=
  ⟨atTime_strong u t, atTime_integrable u t⟩

set_option maxHeartbeats 850000 in
/-- Physical identification at any prescribed time and point on the bands.
The graph may be defined arbitrarily outside the bands. -/
theorem Represents.physical [SigmaFinite μ] (h : D.Represents W μ p)
    {q : ℝ → ℝ} (hq : D.q = fun y => (q y : ℂ))
    {K : ℝ → ℝ → ℝ} (hK : GraphKernel.Agrees K D.α D.c D.χ)
    {t : T} (ht : W.w t ≤ 1) (hu : ‖u‖ ≤ 1/32)
    {f : Field} (hf : Measurable f)
    (hrep : GraphKernel.Represents μ (atTime u t) f)
    (x : Point) (hx : x.2 ∈ domain ε) :
    coord (domain ε) m 0 (synth μ (coeff (p.sum u)) x.1 t) ⟨x.2,hx⟩ =
      ((GraphLevel.graphPotential K (W.ω t) q f x -
        GraphLevel.graphPotential K (W.ω t) q 0 x : ℝ) : ℂ) -
      ∫ k, GraphKernel.diagonal D.α D.c D.χ q (W.ω t) (atTime u t) x 0 k
        ∂GraphKernel.frequencies (Fin 1) μ := by
  have h₀ := D.weight.profile (Nat.zero_le m)
  rw [iteratedDeriv_zero, hq] at h₀
  have hq' : Continuous q := by
    simpa [Function.comp_def] using (Complex.continuous_re.comp h₀.continuous)
  have hb : ∀ y, |q y| ≤ D.Q := by simpa using h₀.bound
  have hs : ∀ y ∉ domain ε, q y = 0 := fun y hy =>
    Complex.ofReal_eq_zero.mp (h₀.support y hy)
  have hm : GraphKernel.mass μ (W.ω t) (atTime u t) ≤ 1/32 :=
    (atTime_mass u t).trans ((mul_le_of_le_one_left (norm_nonneg _) ht).trans hu)
  obtain ⟨_,_,_,he,_⟩ := GraphKernel.synthesis D.ha D.hb D.hc hK D.cutoff D.bound
    hq' hb hs (atTime_data u t) (W.ω_pos t).le D.order D.upper hx hf hrep hm
  exact (h.diagonal (u := u) (by linarith) hq t x hx).unique he

end GsqgSingular.Horizontal.KernelData

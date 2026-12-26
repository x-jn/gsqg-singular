/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.GraphLevelErrorAnalytic
public import GsqgSingular.GraphLevelErrorFourier
public import GsqgSingular.Horizontal.Physical

@[expose] public section

/-!
# Physical representatives of the periodic graph correction

The series converges in the path Banach space. Its synthesis at any
fixed point is the periodic-minus-planar potential with the flat
background subtracted, including for the Lebesgue convention.
-/

noncomputable section
open Set MeasureTheory
namespace GsqgSingular.GraphLevel.ErrorMode.Family
open Horizontal Horizontal.VerticalJet Horizontal.StarProduct Horizontal.Weights
open Horizontal.KernelData (Strip atTime_data)

variable {T : Type*} [TopologicalSpace T] [CompactSpace T] [FirstCountableTopology T]
    {m : ℕ} {ε : ℝ} {μ : Measure ℝ} {D : Family ε m} {W : Weights T}

set_option synthInstance.maxHeartbeats 120000

variable {p : FormalMultilinearSeries ℂ (Strip W μ ε m) (Strip W μ ε m)}
    {u : Strip W μ ε m}

set_option maxHeartbeats 600000 in
theorem Represents.hasSum (h : D.Represents W μ p) (hu : 8*‖u‖ < 1) :
    HasSum (fun n : ℕ => p (n+1) (fun _ => u)) (p.sum u) := by
  have hs := p.hasSum (x := u) (by simpa using h.bounds.in_radius hu)
  simpa [Finset.sum_range_succ, h.zero] using (hasSum_nat_add_iff' 1).mpr hs

set_option maxHeartbeats 800000 in
theorem Represents.diagonal (h : D.Represents W μ p) (hu : 8*‖u‖ < 1)
    {q : ℝ → ℝ} (hq : D.q = fun y => (q y : ℂ)) (t : T) (x : Point)
    (hx : x.2 ∈ domain ε) :
    HasSum (fun n : ℕ =>
      ∫ k, ErrorMode.diagonal D.α D.L D.δ q (W.ω t) (atTime u t) x n k
        ∂GraphKernel.frequencies (Fin (n+1)) μ)
      (coord (domain ε) m 0 (synth μ (coeff (p.sum u)) x.1 t) ⟨x.2,hx⟩) := by
  let y : domain ε := ⟨x.2,hx⟩
  let L := (coordCLM (domain ε) m 0 y).comp (W.synthCLM μ (domain ε) m t x.1)
  have he (n : ℕ) : L (p (n+1) (fun _ => u)) =
      ∫ k, ErrorMode.diagonal D.α D.L D.δ q (W.ω t) (atTime u t) x n k
        ∂GraphKernel.frequencies (Fin (n+1)) μ := by
    refine (h.synthesis n (fun _ => u) t x.1 y).trans ?_
    rw [hq]
    rfl
  have hs := L.hasSum (h.hasSum hu)
  simp only [he] at hs
  exact hs

set_option maxHeartbeats 850000 in
/-- Physical identification at any prescribed time and point on the bands.
The graph may be defined arbitrarily outside the bands. -/
theorem Represents.physical [SigmaFinite μ] (h : D.Represents W μ p)
    {q : ℝ → ℝ} (hq : D.q = fun y => (q y : ℂ))
    {t : T} (ht : W.w t ≤ 1) (hu : ‖u‖ ≤ 1/32)
    {f : Field} (hf : Measurable f)
    (hrep : GraphKernel.Represents μ (atTime u t) f)
    (x : Point) (hx : x.2 ∈ domain ε) :
    let Dp := graphPotential (onPeriod D.L (periodicKernel D.α D.δ)) (W.ω t) q
    let G := graphPotential (Riesz.G D.α) (W.ω t) q
    coord (domain ε) m 0 (synth μ (coeff (p.sum u)) x.1 t) ⟨x.2,hx⟩ =
      (((Dp f x - G f x) - (Dp 0 x - G 0 x) : ℝ) : ℂ) := by
  intro Dp G
  have h₀ := D.weight.profile (Nat.zero_le m)
  rw [iteratedDeriv_zero, hq] at h₀
  have hq' : Continuous q := by
    simpa [Function.comp_def] using (Complex.continuous_re.comp h₀.continuous)
  have hb : ∀ y, |q y| ≤ D.Q := by simpa using h₀.bound
  have hs : ∀ y ∉ domain ε, q y = 0 := fun y hy =>
    Complex.ofReal_eq_zero.mp (h₀.support y hy)
  have hm : GraphKernel.mass μ (W.ω t) (atTime u t) ≤ 1/32 :=
    (atTime_mass u t).trans ((mul_le_of_le_one_left (norm_nonneg _) ht).trans hu)
  obtain ⟨_,_,he,_⟩ := ErrorMode.synthesis D.period
    hq' hb hs (atTime_data u t) (W.ω_pos t).le D.order D.upper hx hf hrep hm
  exact (h.diagonal (u := u) (by linarith) hq t x hx).unique he


set_option maxHeartbeats 950000 in
/-- The flat background cancels between the two graph displacements. -/
theorem Represents.physical_sub [SigmaFinite μ] (h : D.Represents W μ p)
    {q : ℝ → ℝ} (hq : D.q = fun y => (q y : ℂ))
    {v : Strip W μ ε m} {t : T} (ht : W.w t ≤ 1) (hu : ‖u‖ ≤ 1/32) (hv : ‖v‖ ≤ 1/32)
    {f g : Field} (hf : Measurable f) (hg : Measurable g)
    (hfu : GraphKernel.Represents μ (atTime u t) f)
    (hgv : GraphKernel.Represents μ (atTime v t) g) (x : Point) (hx : x.2 ∈ domain ε) :
    let Dp := graphPotential (onPeriod D.L (periodicKernel D.α D.δ)) (W.ω t) q
    let G := graphPotential (Riesz.G D.α) (W.ω t) q
    coord (domain ε) m 0 (synth μ (coeff (p.sum u - p.sum v)) x.1 t) ⟨x.2,hx⟩ =
      (((Dp f x - G f x) - (Dp g x - G g x) : ℝ) : ℂ) := by
  intro Dp G
  let L := (coordCLM (domain ε) m 0 ⟨x.2,hx⟩).comp (W.synthCLM μ (domain ε) m t x.1)
  have hu' : L (p.sum u) = (((Dp f x - G f x) - (Dp 0 x - G 0 x) : ℝ) : ℂ) :=
    h.physical hq ht hu hf hfu x hx
  have hv' : L (p.sum v) = (((Dp g x - G g x) - (Dp 0 x - G 0 x) : ℝ) : ℂ) :=
    h.physical hq ht hv hg hgv x hx
  change L (p.sum u - p.sum v) = _
  rw [map_sub,hu',hv',← Complex.ofReal_sub,sub_sub_sub_cancel_right]

end GsqgSingular.GraphLevel.ErrorMode.Family

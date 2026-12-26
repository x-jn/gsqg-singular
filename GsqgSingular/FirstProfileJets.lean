/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.FirstProfileShape
public import GsqgSingular.GraphLevelUniform

@[expose] public section

/-!
# Spatial bounds after periodization and physical scaling

Every derivative through order m costs the corresponding power of δ⁻¹.
The constants in the conclusion are uniform in the periods, time interval
and trial parameters. The input jets are those of Z(s,fX,y).
-/

noncomputable section
namespace GsqgSingular.FirstProfile

open Set Filter GraphLevel FirstScale
open GraphLevel.Estimates (Bounded domain rescale)
open scoped Real ContDiff

variable {T P δ e t f B : ℝ} {Z : Event → ℝ} {p φ : ℝ → ℝ}

theorem iterated_periodize (hP : 0 < P) (hw : 5/2 < P) {w : Field}
    (h0 : ∀ q : Point, 5/4 ≤ |q.2| → w q = 0) (k : ℕ) (z : Point) :
    iteratedFDeriv ℝ k (periodize hP w) z = iteratedFDeriv ℝ k w (wrap hP z) := by
  obtain ⟨n,hn⟩ := center_translates hP z.2
  rw [((periodize_local hP hw h0 z n hn).iteratedFDeriv ℝ k).eq_of_nhds,
    iteratedFDeriv_comp_sub]
  simp only [wrap,Prod.sub_def,sub_zero,hn]

theorem scaled_norm (hP : 0 < P) (hw : 5/2 < P) (hδ : 0 < δ)
    {w : Field} (h0 : ∀ q : Point, 5/4 ≤ |q.2| → w q = 0)
    {k : ℕ} (hc : ContDiff ℝ k w) (z : Point) :
    δ^k * ‖iteratedFDeriv ℝ k (fun x => periodize hP w (δ⁻¹ • x)) z‖ =
      ‖iteratedFDeriv ℝ k w (wrap hP (δ⁻¹ • z))‖ := by
  rw [iteratedFDeriv_comp_const_smul δ⁻¹ (periodize_smooth hP hw h0 hc),
    norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),inv_pow,
    mul_inv_cancel_left₀ (by positivity),iterated_periodize hP hw h0]

/-- Common bound for the first profile. Use n = 4 on the whole strip.
At the initial trace the same statement holds for each n. -/
theorem spatial (he : 0 < e) (he' : e ≤ 1/10) (h : Band.Bump e φ)
    (n : ℕ) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {T P δ t f : ℝ} {Z : Event → ℝ} (hP : 0 < P),
      5/2 < P → 0 < δ → 0 < T → t ∈ Icc 0 T →
      Admissible e (Icc (-T) 0) (signedDensity φ) Z →
      let g := rescale Z (t-T) f
      Bounded (domain e) (n+1) B g →
      (∀ x ∈ domain e, ‖fderivWithin ℝ g (domain e) x (0,1)‖ ≤ 1/16) →
      let W₁ := scalar hP T f δ (signedDensity φ) Z t
      ContDiff ℝ (n+1 : ℕ) W₁ ∧ ∀ k ≤ n+1, ∀ z, δ^k * ‖iteratedFDeriv ℝ k W₁ z‖ ≤ C := by
  obtain ⟨C,hC,hc⟩ := Estimates.W_spatial_bound he he' n hB
    (signedDensity_smooth h) (signedDensity_support h)
  refine ⟨C,hC,?_⟩
  intro T P δ t f Z hP hw hδ hT ht A g hg hv W₁
  let w := scalarPath (signedDensity φ) (fun _ => f) (firstGraph T Z) t
  have hn := normalized h he'
  have h0 (q : Point) : 5/4 ≤ |q.2| → w q = 0 :=
    ((first_admissible hT A).W_bounds ht q.1 q.2 hn.upper hn.mass).2.2
  obtain ⟨hr,hb⟩ := hc (firstGraph T Z) (fun _ => f) t hg hv
  refine ⟨(periodize_smooth hP hw h0 hr).comp (contDiff_id.const_smul δ⁻¹),?_⟩
  intro k hk z
  have hk' : ContDiff ℝ k w := hr.of_le (by exact_mod_cast hk)
  exact (scaled_norm hP hw hδ h0 hk' z).trans_le (hb k hk _)

end GsqgSingular.FirstProfile

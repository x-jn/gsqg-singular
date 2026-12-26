/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.StripLimitSharp
public import GsqgSingular.StripLimitLocal

@[expose] public section

/-!
# Localized singularity and first-order closure of the equation

This is a conditional reduction from true finite rows. No assumption
about existence of a solution at the limiting initial datum, or about
a point of singularity of such a solution, enters the reduction.
The terminal velocity satisfies the Fourier law and the filled-in scalar
satisfies the transport equation in the one-sided sense. On every fixed
neighbourhood of the origin the velocity derivative and the scalar
Hessian become arbitrarily large on every sufficiently late slice.
-/

noncomputable section
open Set Filter
open scoped Topology NNReal
namespace GsqgSingular.StripLimit
open SmoothStability SmoothLimit Scales LayerScale

variable {α b first c C r R : ℝ} {g : Rows} {q : Profile} {u : ℕ → Velocity}
variable {θ : ℕ → Path} {f : ℕ → Smooth}

theorem from_lengths_endpoint (hα : 1 < α) (hu : α < 2) (hb : 0 < b)
    (hc : 0 < c) (hC : 0 < C) (hf : 0 < first) (hr : 0 < r) (hR : 0 < R)
    (hs : ∀ n, Solves α (f n).val (T b) (θ n) (u n))
    (he : Expansion (T b) (amplitudes α b first g) q θ)
    (hg : ∀ n, Growth b c C n (g n))
    (hi : BoundedJets f)
    (hp : ScaledJets b first g q (Icc 0 (T b)) 4)
    (hj : ∀ m ≤ 2, ScaledJets b first g q (Icc 0 (T b)) m)
    (hd : ∀ n i, i ≤ n →
      Terminal.AreaDrop (q n i (T b)) 1 (width b first (g n) i (T b)) r R) :
    ∃ (f₀ : Smooth) (φ : ℕ → ℕ), StrictMono φ ∧ Tendsto (f ∘ φ) atTop (𝓝 f₀) ∧
      BlowupAt α (T b) (center f₀.val) ∧
      ∃ χ v, Maximal α (center f₀.val) χ v ∧ Diverges α χ (T b) ∧
        ∃ (A : ℝ → ℝ) (M : ℝ) (B : ℝ → ℝ) (z : Field),
          VelocityTrace (T b) v (Ioo 0 1) M B ∧
          ContDiff ℝ 1 z ∧ Periodic z ∧ TendstoUniformly χ z (𝓝[<] (T b)) ∧
          TendstoUniformly (fun t => fderiv ℝ (χ t)) (fderiv ℝ z) (𝓝[<] (T b)) ∧
          (∀ β ∈ Ioo 0 (α - 1), ∀ x y,
            dist (gradient z x) (gradient z y) ≤ A β * dist x y ^ β) ∧
          (∀ β ∈ Ioo 0 (α - 1), ∀ γ : ℝ, 0 ≤ γ → γ < β →
            SmoothTrace.SeminormLimit (T b) γ (fun t => gradient (χ t)) (gradient z)) ∧
          TendstoUniformly (fun n x => θ (φ n) (T b) x - mean f₀.val) z atTop ∧
          (∀ x, z x ≤ z 0) ∧ ¬ CriticalAtZero α z ∧
          VelocityLaw α z (v (T b)) ∧
          (∀ x, HasDerivWithinAt (fun t => closeScalar (T b) χ z t x)
            (-(fderiv ℝ z x (v (T b) x))) (Iic (T b)) (T b)) ∧
          (∀ W ∈ 𝓝 (0 : Point), ∀ L : ℝ≥0, ¬ LipschitzOnWith L (v (T b)) W) ∧
          DivergesAtZero α (T b) χ v := by
  obtain ⟨f₀, φ, hφ, hlim, hbl, χ, v, hm, hd', A, M, B, z, hvel, hz, pz,
    h₀, h₁, hh, hsem, hclosed, hmax, hcrit⟩ :=
    from_lengths_sharp_bounded hα hu hb hc hC hf hr hR hs he hg hi hp hj hd
  have hT := T_pos b
  have hsol (s : ℝ) (h : 0 < s) (hst : s < T b) : Solves α (center f₀.val) s χ v :=
    hm.solves s h (((ENNReal.ofReal_lt_ofReal_iff hT).mpr hst).trans_eq hbl.2.2.1.symm)
  exact ⟨f₀, φ, hφ, hlim, hbl, χ, v, hm, hd', A, M, B, z, hvel, hz, pz,
    h₀, h₁, hh, hsem, hclosed, hmax, hcrit, terminal_law hT hsol hvel hz.continuous h₀,
    terminal_transport hT hsol hvel h₀ h₁,
    fun _ hW L => terminal_not_lipschitz hα hu hT hsol hvel h₁ hcrit hW L,
    local_divergence hα hu hT hsol hvel h₁ hcrit⟩

end GsqgSingular.StripLimit

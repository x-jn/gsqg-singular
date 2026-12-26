/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.StripLimit
public import Mathlib.Analysis.Calculus.UniformLimitsDeriv

@[expose] public section

/-!
# A terminal scalar in C¹ with Hölder first derivatives

Mode convergence and compactness on the fundamental cell give uniform
limits for the scalar and each first derivative. Passing to the derivative
of the limit identifies both partials, on the whole periodic lift.
-/

noncomputable section
open Set Filter
open scoped Topology
namespace GsqgSingular.StripLimit
open SmoothStability SmoothLimit

variable {α T M E : ℝ} {f : Field} {ψ : Path} {v : Velocity}
variable {J : Set ℝ} {A : ℝ → ℝ}

def gradient (f : Field) (x : Point) : Point :=
  (fderiv ℝ f x (1,0), fderiv ℝ f x (0,1))

/-- An actual spatially C¹ terminal field. The derivative convergence
is in operator norm, uniformly on the lift. -/
def ScalarTrace (T : ℝ) (ψ : Path) (J : Set ℝ) (A : ℝ → ℝ) : Prop :=
  ∃ z : Field, ContDiff ℝ 1 z ∧ Periodic z ∧ TendstoUniformly ψ z (𝓝[<] T) ∧
    TendstoUniformly (fun t => fderiv ℝ (ψ t)) (fderiv ℝ z) (𝓝[<] T) ∧
    (∀ β ∈ J, ∀ x y, dist (gradient z x) (gradient z y) ≤ A β * dist x y ^ β) ∧
    ∀ β ∈ J, ∀ γ : ℝ, 0 ≤ γ → γ < β →
      SmoothTrace.SeminormLimit T γ (fun t => gradient (ψ t)) (gradient z)

/-- Bounds for the scalar and its two first derivatives. -/
def ScalarBounds (T : ℝ) (ψ : Path) (J : Set ℝ) (M : ℝ) (A : ℝ → ℝ) : Prop :=
  ∀ w : List Bool, w.length ≤ 1 → ∀ t ∈ Ico 0 T,
    (∀ x, ‖differential w (ψ t) x‖ ≤ M) ∧
    ∀ β ∈ J, ∀ x y, dist (differential w (ψ t) x) (differential w (ψ t) y)
      ≤ A β * dist x y ^ β

theorem ScalarTrace.sub_const (h : ScalarTrace T ψ J A) (b : ℝ) :
    ScalarTrace T (fun t x => ψ t x - b) J A := by
  obtain ⟨z, hz, hp, h₀, h₁, hh, hs⟩ := h
  refine ⟨fun x => z x - b, hz.sub contDiff_const, fun x k => congrArg (· - b) (hp x k),
    ?_, ?_, ?_, ?_⟩
  · refine Metric.tendstoUniformly_iff.mpr fun ε hε => ?_
    filter_upwards [Metric.tendstoUniformly_iff.mp h₀ ε hε] with t ht
    intro x
    rw [Real.dist_eq, sub_sub_sub_cancel_right, ← Real.dist_eq]
    exact ht x
  · have e (p : Field) : fderiv ℝ (fun x => p x - b) = fderiv ℝ p :=
      funext fun _ => fderiv_sub_const _
    simp only [e]
    exact h₁
  · simpa only [gradient, fderiv_sub_const] using hh
  · have e (p : Field) : gradient (fun x => p x - b) = gradient p := by
      funext x
      simp only [gradient, fderiv_sub_const]
    simpa only [e] using hs

theorem differential_smooth (w : List Bool) (hf : SmoothPeriodic f) :
    SmoothPeriodic (differential w f) := by
  induction w generalizing f with
  | nil => exact hf
  | cons b w ih => exact ih (Decay.smooth_periodic_deriv hf (Spatial.dir b))

private def multiplier : List Bool → Mode → ℂ
  | [], _ => 1
  | b :: w, k => multiplier w k * (Complex.I * (if b then (k.2 : ℂ) else k.1))

private theorem differential_symbol (w : List Bool) (hf : SmoothPeriodic f) (k : Mode) :
    fourier (differential w f) k = multiplier w k * fourier f k := by
  induction w generalizing f with
  | nil => simp [differential, multiplier]
  | cons b w ih =>
    rw [differential, ih (Decay.smooth_periodic_deriv hf (Spatial.dir b)), multiplier, mul_assoc]
    cases b
    · exact congrArg (multiplier w k * ·) (dx_symbol ⟨f, hf⟩ k)
    · exact congrArg (multiplier w k * ·) (dy_symbol ⟨f, hf⟩ k)

theorem ScalarBounds.word_limit (hb : ScalarBounds T ψ J M A) (hT : 0 < T)
    (hs : ∀ b : ℝ, 0 < b → b < T → Solves α f b ψ v)
    (he : ∀ t ∈ Ico 0 T, speedSqMean (v t) ≤ E)
    (hj : ∃ β ∈ J, 0 < β) (w : List Bool) (hw : w.length ≤ 1) :
    ∃ z : Field, Continuous z ∧ Periodic z ∧
      TendstoUniformly (fun t => differential w (ψ t)) z (𝓝[<] T) := by
  obtain ⟨β, hβ, hpos⟩ := hj
  have hi : ∀ᶠ t in 𝓝[<] T, t ∈ Ico 0 T := Ico_mem_nhdsLT hT
  have hp : ∀ᶠ t in 𝓝[<] T, SmoothPeriodic (ψ t) := by
    filter_upwards [hi] with t ht
    obtain ⟨b, htb, hbt⟩ := exists_between ht.2
    exact Lifetime.slice (hs b (ht.1.trans_lt htb) hbt) ⟨ht.1, htb.le⟩
  refine SmoothTrace.uniform_of_fourier (M := M) (C := A β) hpos
    (hp.mono fun _ h => (differential_smooth w h).1.continuous) ?_ ?_
  · filter_upwards [hi, hp] with t ht h
    exact ⟨(differential_smooth w h).2, (hb w hw t ht).1, (hb w hw t ht).2 β hβ⟩
  · intro k
    obtain ⟨z, hz⟩ := SmoothTrace.scalar_mode_limit hT hs he k
    exact ⟨_, (hz.const_mul (multiplier w k)).congr'
      (hp.mono fun _ h => (differential_symbol w h k).symm)⟩

private def asLinear (p : Point) : Point →L[ℝ] ℝ :=
  p.1 • ContinuousLinearMap.fst ℝ ℝ ℝ + p.2 • ContinuousLinearMap.snd ℝ ℝ ℝ

private theorem asLinear_eq (L : Point →L[ℝ] ℝ) : asLinear (L (1,0), L (0,1)) = L := by
  refine ContinuousLinearMap.ext fun x => ?_
  change L (1,0) * x.1 + L (0,1) * x.2 = L x
  rw [mul_comm, mul_comm (L (0,1))]
  exact (EnergyUnique.gradient_components L x).symm

private theorem asLinear_dist (p q : Point) :
    dist (asLinear p) (asLinear q) ≤ 2 * dist p q := by
  rw [dist_eq_norm, dist_eq_norm, two_mul]
  have hsub : asLinear p - asLinear q = asLinear (p - q) := by
    refine ContinuousLinearMap.ext fun x => ?_
    change p.1 * x.1 + p.2 * x.2 - (q.1 * x.1 + q.2 * x.2) =
      (p.1 - q.1) * x.1 + (p.2 - q.2) * x.2
    ring
  rw [hsub, asLinear]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul]
  exact add_le_add ((mul_le_of_le_one_right (norm_nonneg _)
    (ContinuousLinearMap.norm_fst_le ℝ ℝ ℝ)).trans (norm_fst_le _))
    ((mul_le_of_le_one_right (norm_nonneg _)
      (ContinuousLinearMap.norm_snd_le ℝ ℝ ℝ)).trans (norm_snd_le _))

private theorem identify_gradient {z : Field} {p : Point → Point}
    (h : ∀ᶠ t in 𝓝[<] T, SmoothPeriodic (ψ t))
    (h₀ : TendstoUniformly ψ z (𝓝[<] T))
    (hp : Continuous p)
    (h₁ : TendstoUniformly (fun t => gradient (ψ t)) p (𝓝[<] T)) :
    ContDiff ℝ 1 z ∧ gradient z = p ∧
      TendstoUniformly (fun t => fderiv ℝ (ψ t)) (fderiv ℝ z) (𝓝[<] T) := by
  have hD : TendstoUniformly (fun t => fderiv ℝ (ψ t)) (fun x => asLinear (p x))
      (𝓝[<] T) := by
    refine Metric.tendstoUniformly_iff.mpr fun ε hε => ?_
    filter_upwards [Metric.tendstoUniformly_iff.mp h₁ (ε/2) (half_pos hε)] with t ht
    intro x
    have he : asLinear (gradient (ψ t) x) = fderiv ℝ (ψ t) x := asLinear_eq _
    have hd := asLinear_dist (p x) (gradient (ψ t) x)
    rw [he] at hd
    exact hd.trans_lt ((mul_lt_mul_of_pos_left (ht x) (by norm_num : (0:ℝ)<2)).trans_eq
      (by ring))
  have hder (x : Point) : HasFDerivAt z (asLinear (p x)) x := by
    refine hasFDerivAt_of_tendstoUniformlyOnFilter
      (hD.tendstoUniformlyOnFilter.mono_right le_top) ?_
      (Eventually.of_forall fun y => h₀.tendsto_at y)
    filter_upwards [tendsto_fst.eventually h] with r hr
    exact (hr.1.differentiable (by simp) r.2).hasFDerivAt
  have he : fderiv ℝ z = fun x => asLinear (p x) := funext fun x => (hder x).fderiv
  refine ⟨contDiff_one_iff_fderiv.mpr ⟨fun x => (hder x).differentiableAt, ?_⟩, ?_, by rw [he]; exact hD⟩
  · rw [he]
    exact (hp.fst.smul continuous_const).add (hp.snd.smul continuous_const)
  · funext x
    simp [gradient, he, asLinear]

/-- Uniform scalar and gradient bounds, a spatial modulus and bounded
kinetic energy suffice for a terminal C¹ trace. -/
theorem ScalarBounds.terminal (hb : ScalarBounds T ψ J M A) (hT : 0 < T)
    (hs : ∀ b : ℝ, 0 < b → b < T → Solves α f b ψ v)
    (he : ∀ t ∈ Ico 0 T, speedSqMean (v t) ≤ E)
    (hj : ∃ β ∈ J, 0 < β) : ScalarTrace T ψ J A := by
  obtain ⟨z, _, pz, h₀⟩ := hb.word_limit hT hs he hj [] (by decide)
  obtain ⟨a, ha, _, h₁⟩ := hb.word_limit hT hs he hj [false] le_rfl
  obtain ⟨b, hb', _, h₂⟩ := hb.word_limit hT hs he hj [true] le_rfl
  have hi : ∀ᶠ t in 𝓝[<] T, t ∈ Ico 0 T := Ico_mem_nhdsLT hT
  have h : ∀ᶠ t in 𝓝[<] T, SmoothPeriodic (ψ t) := by
    filter_upwards [hi] with t ht
    obtain ⟨r, htr, hrt⟩ := exists_between ht.2
    exact Lifetime.slice (hs r (ht.1.trans_lt htr) hrt) ⟨ht.1, htr.le⟩
  have hg : TendstoUniformly (fun t => gradient (ψ t)) (fun x => (a x, b x)) (𝓝[<] T) := by
    refine Metric.tendstoUniformly_iff.mpr fun ε hε => ?_
    filter_upwards [Metric.tendstoUniformly_iff.mp h₁ ε hε,
      Metric.tendstoUniformly_iff.mp h₂ ε hε] with t ht ht'
    exact fun x => max_lt (ht x) (ht' x)
  obtain ⟨hz, heq, hD⟩ := identify_gradient h h₀ (ha.prodMk hb') hg
  rw [← heq] at hg
  have hh (β : ℝ) (hβ : β ∈ J) : ∀ᶠ t in 𝓝[<] T, ∀ x y,
      dist (gradient (ψ t) x) (gradient (ψ t) y) ≤ A β * dist x y ^ β :=
    hi.mono fun t ht x y => max_le ((hb [false] le_rfl t ht).2 β hβ x y)
      ((hb [true] le_rfl t ht).2 β hβ x y)
  refine ⟨z, hz, pz, h₀, hD, ?_, fun β hβ _ hγ hγβ =>
    SmoothTrace.seminorm_limit hg (hh β hβ) hγ hγβ⟩
  exact fun β hβ x y => le_of_tendsto ((hg.tendsto_at x).dist (hg.tendsto_at y))
    ((hh β hβ).mono fun _ ht => ht x y)

end GsqgSingular.StripLimit

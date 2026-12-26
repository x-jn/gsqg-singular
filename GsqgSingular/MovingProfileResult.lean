/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.MovingProfileInput
public import GsqgSingular.MovingProfileIntegral
public import GsqgSingular.ScalesUniform

@[expose] public section

/-!
# A moving profile at a successor index

The same matrix enters the stretching iteration and the causal
observation lemma. The estimate on the integrated vertical drift
uses the same square kernel, physical clock and speed.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff Topology
namespace GsqgSingular.MovingProfile

open MovingFrame OldField StripTimes PacketBudget TimeChange FrameChain
open GraphLevel (signedDensity Admissible scalarPath Event)
open Scales (L T H Q)

variable {α b R e lo hi κ D F τ c₀ E M : ℝ} {φ : ℝ → ℝ} {i : ℕ}

theorem successor_L (b : ℝ) (i : ℕ) : L b (i+1) = nextScale (L b i) :=
  Scales.L_succ b i

theorem successor_Q (b : ℝ) (i : ℕ) : Q b (i+1) = q (L b i) := by
  rw [Scales.Q,successor_L]
  rfl

theorem stage_clock (y : Stage b) (i : ℕ) (ha : 1 < α) :
    Change 0 (T b) (y.speed α i) ∧ ContinuousOn (y.speed α i) (Icc 0 (T b)) := by
  have h := zero_lt_one.trans ha
  have hg : ContinuousOn y.F.g (Icc 0 (T b)) :=
    fun t ht => (y.F.dg _ ht).continuousWithinAt
  exact ⟨StretchClock.global_change y.F (Scales.T_pos _).le (Scales.H_pos _ _) h,
    continuousOn_const.mul ((hg.div_const _).rpow_const fun _ _ => Or.inr h.le)⟩

theorem observed {f : ℝ} {W : ℝ → Field} {t : ℝ} (hc : ContDiff ℝ 1 (W t))
    (hb : ∀ z, W t z ∈ Icc 0 1)
    (h₁ : ∀ z : Point, |z.2| ≤ 3/4 → W t z = 1)
    (hM : ∀ z, ‖fderiv ℝ (W t) z‖ ≤ M) :
    Causal.Observed.LaterProfile α b M i ((wave α (L b i) f W).A t) (W t) :=
  later α hc hb h₁ hM

theorem uniform_of_range {f : Field} (hc : ContDiff ℝ 1 f)
    (hr : ∀ z, f z ∈ Icc 0 1) : Uniform 1 f :=
  ⟨hc.continuous.measurable,fun z => (abs_of_nonneg (hr z).1).le.trans (hr z).2⟩

theorem core_of_plateau {f : Field}
    (h : ∀ z : Point, |z.2| ≤ 3/4 → f z = 1) : Core f :=
  fun z hz => (h z hz).trans (h 0 (by norm_num)).symm

/-- The intrinsic, unprojected motion criterion for a model. -/
def Swept (α b : ℝ) (i : ℕ) (y : Stage b) (W : Path) : Prop :=
  let g := drift α (Causal.Observed.cutoff α b i) (y.speed α i) W
  IntervalIntegrable g volume 0 (T b) ∧
    (∫ t in (0:ℝ)..T b, g t) ≤ L b (i+1)^(-37:ℝ)

/-- Scalar and graph estimates sufficient for the unprojected wave.
The strip scales, times, wave matrices and observation are concrete.
The frequency and eigenfunction may be selected separately at every
index of every trial. -/
theorem moving_strip_split (ha : 1 < α) (hu : α < 2)
    (s : Band.Scales (α-1) R e) (hp : Band.Bump e φ)
    (hlo : 0 < lo) (hhi : lo ≤ hi) (hκ : 0 < κ) (hD : 0 ≤ D) (hF : 0 ≤ F) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ {d : WaveBounds} {τ c₀ E Dg : ℝ}, d.lo = lo → d.hi = hi →
      d.shear = baseSpeed α φ → d.lower ≤ c → C ≤ d.upper → 0 ≤ τ → 0 < c₀ → 0 ≤ E → 0 ≤ Dg →
      ∀ᶠ b : ℝ in atTop, ∀ (i : ℕ) (y : Stage b)
        {a f μ V J M : ℝ} {B B' : ℝ → ℝ} {u : ℝ → ℂ}
        {Z : Event → ℝ} {W : ℝ → Field},
        let l := L b i
        let v := y.speed α i
        let lam := TimeChange.freq f (T b) y.F.g
        let S := FirstScale.duration c₀ f (nextScale l)
        f ∈ Icc lo hi → Band.SmoothWave e φ (α-1) f μ u →
        (∀ x ∈ Band.I e, κ ≤ (u x).re) →
        a ∈ Icc 0 (T b) → (∫ t in (0:ℝ)..a, v t) ≤ q l ^ (-1000:ℝ) →
        Late a (T b) α J l (q l) S f y.F.g B B' v V →
        (∀ t ∈ Icc 0 (T b), ContDiff ℝ 1 (W t)) →
        (∀ t ∈ Icc 0 (T b), ∀ z, W t z ∈ Icc 0 1) →
        (∀ t ∈ Icc 0 (T b), ∀ z : Point, |z.2| ≤ 3/4 → W t z = 1) →
        (∀ t ∈ Icc 0 (T b), ∀ z, ‖fderiv ℝ (W t) z‖ ≤ M) →
        (Continuous fun z : Icc (0:ℝ) (T b) × Point => W z.1.val z.2) →
        Admissible e (Icc a (T b)) (signedDensity φ) Z →
        EqOn W (scalarPath (signedDensity φ) lam Z) (Icc a (T b)) →
        (∀ t ∈ Icc 0 (T b), clock (T b) v t ≤ -S →
          ∀ z : Point, |z.1| ≤ radius α 20 l → |W t z-strip φ z| ≤ E*epsilon l^2) →
        (∀ t ∈ Icc a (T b), ∀ X, size e lam Z t X
          (Dg * (epsilon l ^ 2 + amplitude l f (clock (T b) v t)))) →
        (∀ t ∈ Icc a (T b), clock (T b) v t ∈ Icc (-S) 0 →
          localGraph α e l D (Icc a (T b)) lam Z u t (amplitude l f (clock (T b) v t))) →
        terminalVariation α l F a (T b) τ v W →
        (wave α l f W).next d α τ c₀ i y ∧
        (∀ t ∈ Icc 0 (T b), Causal.Observed.LaterProfile α b M i
          ((wave α l f W).A t) (W t)) ∧
        Swept α b i y W := by
  obtain ⟨c,C,hc,hC,h⟩ := physical_input ha hu s hp hlo hhi hκ hD hF
  refine ⟨c,C,hc,hC,?_⟩
  intro d τ c₀ E Dg h₁ h₂ h₃ h₄ h₅ hτ h₀ hE hDg
  filter_upwards [Scales.eventually_all_L (h h₄ h₅ hτ h₀ hE),
    Scales.eventually_all_L (graph_drift ha hu hp s.thin hlo hDg),
    Scales.eventually_all_L (cutoff_lower ha hu)] with b hA hB hd
  intro i y a f μ V J M B B' u Z W l v lam S hf hw hk hmem hsmall hc
    hdiff hr he hM hcont hz heq herr hsize hlate hvar
  have hb := fun t ht => uniform_of_range (hdiff t ht) (hr t ht)
  have hcore := fun t ht => core_of_plateau (he t ht)
  obtain ⟨hg,hv⟩ := stage_clock y i ha
  refine ⟨⟨by rw [h₁,h₂]; exact hf,?_⟩,
    fun t ht => observed (hdiff _ ht) (hr _ ht) (he _ ht) (hM _ ht),?_⟩
  · rw [successor_Q,successor_L,h₃]
    exact hA i hf hw hk hg hmem hc.rescale hc.coefficients hb hcore hcont hz heq herr hlate hvar
  · rw [Swept,successor_L]
    exact hB i (hd i) hf.1 hmem hg hv hsmall hc.coefficients.length hb hcore hcont hz heq hsize

/-- Specialization when the global size estimate has the same constant
as the local error bound. -/
theorem moving_strip (ha : 1 < α) (hu : α < 2)
    (s : Band.Scales (α-1) R e) (hp : Band.Bump e φ)
    (hlo : 0 < lo) (hhi : lo ≤ hi) (hκ : 0 < κ) (hD : 0 ≤ D) (hF : 0 ≤ F) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ {d : WaveBounds} {τ c₀ E : ℝ}, d.lo = lo → d.hi = hi →
      d.shear = baseSpeed α φ → d.lower ≤ c → C ≤ d.upper → 0 ≤ τ → 0 < c₀ → 0 ≤ E →
      ∀ᶠ b : ℝ in atTop, ∀ (i : ℕ) (y : Stage b)
        {a f μ V J M : ℝ} {B B' : ℝ → ℝ} {u : ℝ → ℂ}
        {Z : Event → ℝ} {W : ℝ → Field},
        let l := L b i
        let v := y.speed α i
        let lam := TimeChange.freq f (T b) y.F.g
        let S := FirstScale.duration c₀ f (nextScale l)
        f ∈ Icc lo hi → Band.SmoothWave e φ (α-1) f μ u →
        (∀ x ∈ Band.I e, κ ≤ (u x).re) →
        a ∈ Icc 0 (T b) → (∫ t in (0:ℝ)..a, v t) ≤ q l ^ (-1000:ℝ) →
        Late a (T b) α J l (q l) S f y.F.g B B' v V →
        (∀ t ∈ Icc 0 (T b), ContDiff ℝ 1 (W t)) →
        (∀ t ∈ Icc 0 (T b), ∀ z, W t z ∈ Icc 0 1) →
        (∀ t ∈ Icc 0 (T b), ∀ z : Point, |z.2| ≤ 3/4 → W t z = 1) →
        (∀ t ∈ Icc 0 (T b), ∀ z, ‖fderiv ℝ (W t) z‖ ≤ M) →
        (Continuous fun z : Icc (0:ℝ) (T b) × Point => W z.1.val z.2) →
        Admissible e (Icc a (T b)) (signedDensity φ) Z →
        EqOn W (scalarPath (signedDensity φ) lam Z) (Icc a (T b)) →
        (∀ t ∈ Icc 0 (T b), clock (T b) v t ≤ -S →
          ∀ z : Point, |z.1| ≤ radius α 20 l → |W t z-strip φ z| ≤ E*epsilon l^2) →
        (∀ t ∈ Icc a (T b), ∀ X, size e lam Z t X
          (D * (epsilon l ^ 2 + amplitude l f (clock (T b) v t)))) →
        (∀ t ∈ Icc a (T b), clock (T b) v t ∈ Icc (-S) 0 →
          localGraph α e l D (Icc a (T b)) lam Z u t (amplitude l f (clock (T b) v t))) →
        terminalVariation α l F a (T b) τ v W →
        (wave α l f W).next d α τ c₀ i y ∧
        (∀ t ∈ Icc 0 (T b), Causal.Observed.LaterProfile α b M i
          ((wave α l f W).A t) (W t)) ∧
        Swept α b i y W := by
  obtain ⟨c,C,hc,hC,h⟩ := moving_strip_split ha hu s hp hlo hhi hκ hD hF
  refine ⟨c,C,hc,hC,?_⟩
  intro d τ c₀ E h₁ h₂ h₃ h₄ h₅ hτ h₀ hE
  exact h h₁ h₂ h₃ h₄ h₅ hτ h₀ hE hD

end GsqgSingular.MovingProfile
end

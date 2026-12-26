/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.FirstProfileBudget

@[expose] public section

/-!
# A profile perturbation starts the physical matrix chain

All smallness estimates before the last step are estimates for the
scalar alone. The time derivative of the matrix does not require a
mixed high derivative of the graph.
-/

noncomputable section
namespace GsqgSingular.FirstProfile

open Set Filter FirstStretch FrameChain MovingFrame
open Stretch (entries)
open scoped Topology

variable {α δ f D L γ : ℝ} {g : Path} {h m : Field} {d : WaveBounds}

def matrix (α δ : ℝ) (g : Path) (t : ℝ) := jac α (δ^α • g t)

theorem matrix_eq (α δ : ℝ) (g : Path) :
    matrix α δ g = centerMatrix α (δ^α • g) := rfl

theorem jac_add (hu : α ≤ 2) (hh : SmoothPeriodic h) (hm : SmoothPeriodic m) :
    jac α (h+m) = jac α h + jac α m := by
  have H := jac_sub hu (GlobalEnergy.add_reg hh hm) hm
  rw [add_sub_cancel_right] at H
  exact (eq_sub_iff_add_eq.mp H).symm

def baseShear (α δ : ℝ) (h : Field) := (entries (jac α (δ^α • h))).b

def waveShear (α δ : ℝ) (m : Field) := (entries (jac α (δ^α • m))).c

/-- Here h is the flat strip, m the leading wave and g the true strip. -/
structure Perturbation (δ f L D : ℝ) (h m : Field) (g : Path) : Prop where
  pos : 0 < δ
  axis : Axis h
  flat_reg : SmoothPeriodic h
  mode_reg : SmoothPeriodic m
  regular : ∀ t ∈ full L, SmoothPeriodic (g t)
  constant : ∀ t ∈ full L, ∀ x : Point, |x.2| ≤ 17/20 * δ → g t x = h x
  vanish : ∀ x : Point, |x.2| ≤ 17/20 * δ → m x = 0
  small : ∀ t ∈ full L, ∀ x, |g t x - h x| ≤ D * FirstStretch.freq L
  change : ∀ t ∈ full L, ∀ u ∈ full L, ∀ x,
    |g t x - g u x| ≤ D * FirstStretch.freq L * |t-u|
  taylor : ∀ t ∈ full L, ∀ x,
    |g t x - h x - waveAt L f t * m x| ≤ D * (noise L + FirstStretch.freq L ^ 2)

theorem budget (ha : 1 < α) (hu : α < 2) (hD : 0 ≤ D) (hγ : 0 < γ) :
    ∀ᶠ L : ℝ in atTop, ∀ {δ f : ℝ} {h m : Field} {g : Path},
      Perturbation δ f L D h m g → Budget δ (time L) γ (flow α δ g) := by
  filter_upwards [of_profile ha hu hD hγ] with L hP
  intro δ f h m g H
  exact hP H.pos H.axis H.flat_reg H.regular H.constant H.small H.change

theorem trace (hu : α ≤ 2) (H : Perturbation δ f L D h m g) (t : ℝ) (ht : t ∈ full L) :
    traceless (matrix α δ g t) :=
  center_trace (F := δ^α • g) hu (GlobalEnergy.smul_reg (H.regular t ht) (δ^α))

theorem linear_c (ha : 1 < α) (hu : α < 2) (hh : SmoothPeriodic h) (hx : Axis h)
    (hm : SmoothPeriodic m) (r : ℝ) :
    (entries (jac α (δ^α • (h + r • m)))).c = waveShear α δ m * r := by
  have hx' : Axis (δ^α • h) := by
    intro x y he
    simp only [Pi.smul_apply,hx x y he]
  have h₁ := hx'.jac_first ha hu (GlobalEnergy.smul_reg hh (δ^α))
  rw [smul_add,smul_comm (δ^α) r,
    jac_add hu.le (GlobalEnergy.smul_reg hh _) (GlobalEnergy.smul_reg (GlobalEnergy.smul_reg hm _) _),
    jac_smul hu.le (GlobalEnergy.smul_reg hm _) r]
  change (jac α (δ^α • h) (1,0) + r • jac α (δ^α • m) (1,0)).2 = _
  rw [h₁,zero_add,Prod.smul_snd,smul_eq_mul]
  exact mul_comm _ _

theorem matrix_bounds (ha : 1 < α) (hu : α < 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ {D L δ f : ℝ} {g : Path} {h m : Field},
    0 ≤ D → 0 < L → Perturbation δ f L D h m g →
    let A := matrix α δ g
    (∀ t ∈ full L, |(entries (A t)).a| ≤ C*D*FirstStretch.freq L) ∧
    (∀ t ∈ full L, |(entries (A t)).b - baseShear α δ h| ≤ C*D*FirstStretch.freq L) ∧
    (∀ t ∈ full L, |(entries (A t)).c - waveShear α δ m * waveAt L f t| ≤
      C*D*(noise L + FirstStretch.freq L ^ 2)) ∧
    (∀ t ∈ full L, ∀ u ∈ full L, ‖A t - A u‖ ≤ C*D*FirstStretch.freq L*|t-u|) := by
  obtain ⟨C,hC,hc⟩ := jac_diff_bound ha hu
  refine ⟨C,hC,?_⟩
  intro D L δ f g h m hD hL H A
  have hf := freq_pos hL
  have hf' := mul_nonneg hD hf.le
  have hab (t : ℝ) (ht : t ∈ full L) :
      FirstStretch.Box (A t - jac α (δ^α • h)) (C*D*FirstStretch.freq L) := by
    rw [mul_assoc C]
    exact box_norm (hc H.pos hf' (H.regular t ht) H.flat_reg (H.small t ht) (H.constant t ht))
  refine ⟨?_,fun t ht => (hab t ht).b,?_,?_⟩
  · intro t ht
    have hx' : Axis (δ^α • h) := by
      intro x y he
      simp only [Pi.smul_apply,H.axis x y he]
    have h₁ := hx'.jac_first ha hu (GlobalEnergy.smul_reg H.flat_reg (δ^α))
    have h₂ := (hab t ht).a
    change |(A t (1,0) - jac α (δ^α • h) (1,0)).1| ≤ _ at h₂
    rw [h₁,sub_zero] at h₂
    exact h₂
  · intro t ht
    let r := waveAt L f t
    have hη : 0 ≤ D*(noise L + FirstStretch.freq L ^ 2) := by
      unfold noise
      positivity
    have hEq (x : Point) (hx : |x.2| ≤ 17/20 * δ) : g t x = (h + r • m) x := by
      simp only [Pi.add_apply,Pi.smul_apply,H.vanish x hx,smul_zero,add_zero,H.constant t ht x hx]
    have hb (x : Point) : |g t x - (h + r • m) x| ≤ D*(noise L + FirstStretch.freq L ^ 2) := by
      simpa only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,sub_add_eq_sub_sub]
        using H.taylor t ht x
    have he := hc H.pos hη (H.regular t ht)
      (GlobalEnergy.add_reg H.flat_reg (GlobalEnergy.smul_reg H.mode_reg r)) hb hEq
    rw [← linear_c ha hu H.flat_reg H.axis H.mode_reg,mul_assoc C]
    exact (box_norm he).c
  · intro t ht u ht'
    rw [mul_assoc C,mul_assoc C]
    exact hc H.pos (mul_nonneg hf' (abs_nonneg _)) (H.regular t ht) (H.regular u ht')
      (H.change t ht u ht') (fun x hx => (H.constant t ht x hx).trans (H.constant u ht' x hx).symm)

/-- Uniform reduction to two static scalar inequalities. The constant is
chosen before D, the stretch bounds, the first scale and the trial. -/
theorem first (ha : 1 < α) (hu : α < 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ {D : ℝ} {d : WaveBounds},
    d.good → 0 ≤ D → C*D*Real.exp d.hi ≤ d.upper →
    ∀ᶠ b : ℝ in atTop, ∀ f ∈ Icc d.lo d.hi, ∀ {δ : ℝ} {g : Path} {h m : Field},
      Perturbation δ f (Scales.L b 0) D h m g →
      baseShear α δ h ∈ Icc (2*d.lower) (d.upper-d.lower) →
      waveShear α δ m ∈ Icc (2*d.lower) (d.upper-d.lower) →
      ∀ τ, (wave f (matrix α δ g)).first d b τ := by
  obtain ⟨C,hC,hc⟩ := matrix_bounds ha hu
  refine ⟨C,hC,?_⟩
  intro D d hd hD hDu
  filter_upwards [wave_first hd (mul_nonneg hC.le hD) hDu] with b h
  intro f hf δ g h₀ m H hb hw
  have hL : 0 < Scales.L b 0 := by rw [Scales.L_zero]; positivity
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hc hD hL H
  exact h f hf _ (trace hu.le H) h₁ (fun t ht => ⟨_,hb,h₂ t ht⟩)
    (fun t ht => ⟨_,hw,h₃ t ht⟩) h₄

end GsqgSingular.FirstProfile

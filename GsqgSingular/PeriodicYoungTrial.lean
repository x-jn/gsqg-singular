/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.PeriodicYoungContinuity
public import GsqgSingular.TrialSmall
public import GsqgSingular.FirstScale

@[expose] public section

/-!
# The full lattice estimate on the actual finite trials

The threshold is uniform in the truncation, time cutoff, trial, and
frequency scale l above a positive lower bound. The conclusion includes
the support required by the unmodified convolution on the real bands.
-/

noncomputable section
open Set Real MeasureTheory Filter
open scoped Topology
namespace GsqgSingular.PeriodicYoung
open TrialUpdate (Trials packetRate packetRate_bounds)
open TrialYoung (initialData UniformL1)

variable {α c p a l : ℝ}

def Controlled {X : Type*} [TopologicalSpace X] (α δ T l R : ℝ)
    (m N : ℕ) (f : X → Path) : Prop :=
  UniformL1 T f ∧
  ContinuousModes m N l T (fun z => modes α δ (f z)) ∧
  ∀ z,
    (∀ t ∈ Icc 0 T, ∀ q : Point, f z t (-q) = f z t q ∧
      (f z t q ≠ 0 → |q.2| ≤ δ/8) ∧ |f z t q| ≤ exp (-R)) ∧
    (∀ j, BddAbove (values T (modes α δ (f z)) j)) ∧
    Summable (series m N l T (modes α δ (f z))) ∧
    (∑' j, series m N l T (modes α δ (f z)) j) ≤ exp (-R/2)

theorem first_young (ha : 1 < α) (hu : α < 2) (hc : 0 < c) (h₀ : 0 < a)
    (p C : ℝ) (m : ℕ) :
    ∀ᶠ b : ℝ in atTop, ∀ {l δ γ : ℝ} {N : ℕ},
      a ≤ l → 0 < N → (N:ℝ) ≤ Scales.L b 0 ^ p → δ * N = l → 0 < δ → δ ≤ 1 →
      0 < γ → γ ≤ 1/16 → ∀ (W : ℕ → Schauder.Window) (B : ℝ) (n : ℕ),
      Controlled α δ (Scales.T b) l (16 * packetRate α c * Scales.L b 0) m N
        (X:=Trials W α b δ c C) (initialData ha hu.le B n γ) := by
  have hL : Tendsto (fun b => Scales.L b 0) atTop atTop := by simpa using tendsto_exp_atTop
  have hr : 0 < 16 * packetRate α c :=
    mul_pos (by norm_num) (packetRate_bounds (zero_lt_one.trans ha) hc).1
  filter_upwards [hL.eventually (perfield ha hu h₀ hr p m),
    TrialYoung.first_source ha hu.le hc C] with b hg hs
  intro l δ γ N hl hn hP he hδ hd hγ hγ' W B n
  let f : Trials W α b δ c C → Path := initialData ha hu.le B n γ
  have hT := (Scales.T_pos b).le
  obtain ⟨hi,hf⟩ := hs δ γ hδ hγ W B n
  refine ⟨hi,continuousModes_of_uniformL1 ha hu (h₀.trans_le hl) hn he hδ hd hT m hi,?_⟩
  intro z
  have hq (t : ℝ) (ht : t ∈ Icc 0 (Scales.T b)) (q : Point) := hf z ⟨t,ht⟩ q
  have hh : ∀ t ∈ Icc 0 (Scales.T b), ∀ᵐ q ∂volume.restrict (source δ),
      |f z t q| ≤ exp (-(16 * packetRate α c) * Scales.L b 0) :=
    fun t ht => ae_of_all _ fun q => (hq t ht q).2.2
  obtain ⟨h₁,h₂,h₃⟩ := hg hl hn hP he hδ hd hT
    (f:=f z) (fun t ht => (hi.1 z t ht).integrableOn) hh
  refine ⟨?_,h₁,h₂,?_⟩
  · intro t ht q
    obtain ⟨hs',hsp,hbd⟩ := hq t ht q
    refine ⟨hs',fun h => ((hsp h).2).trans ?_,?_⟩
    · nlinarith
    · rw [← neg_mul]
      exact hbd
  · rw [← neg_mul]
    exact h₃

theorem first_rounded (ha : 1 < α) (hu : α < 2) (hc : 0 < c) (hl : 0 < l)
    (hp : 0 < p) (C : ℝ) (m : ℕ) :
    ∀ᶠ b : ℝ in atTop,
      let N := count p (Scales.L b 0)
      let δ := l/N
      0 < N ∧ 0 < δ ∧ δ ≤ 1 ∧ δ * N = l ∧ (N:ℝ) ≤ Scales.L b 0 ^ (p+1) ∧
      ∀ (W : ℕ → Schauder.Window) (B : ℝ) (n : ℕ),
      Controlled α δ (Scales.T b) l (16 * packetRate α c * Scales.L b 0) m N
        (X:=Trials W α b δ c C) (initialData ha hu.le B n (1/16)) := by
  have hL : Tendsto (fun b => Scales.L b 0) atTop atTop := by simpa using tendsto_exp_atTop
  filter_upwards [first_young ha hu hc hl (p+1) C m,hL.eventually (count_scale hp hl)]
    with b h hs
  intro N δ
  obtain ⟨hn,hδ,hd,he,hP⟩ := hs
  exact ⟨hn,hδ,hd,he,hP,h le_rfl hn hP he hδ hd (by norm_num) le_rfl⟩

/-- The period in (st:firstscales), with no need to select the frequency
until after the large-scale threshold has been fixed. -/
theorem first_scaled (ha : 1 < α) (hu : α < 2) (hc : 0 < c) (h₀ : 0 < a)
    (U C : ℝ) (m : ℕ) :
    ∀ᶠ b : ℝ in atTop, ∀ l ∈ Icc a U,
      let N := FirstScale.waveCount α (Scales.L b 0)
      let δ := l/N
      0 < N ∧ 0 < δ ∧ δ ≤ 1 ∧ δ * N = l ∧
      ∀ (W : ℕ → Schauder.Window) (B : ℝ) (n : ℕ),
      Controlled α δ (Scales.T b) l (16 * packetRate α c * Scales.L b 0) m N
        (X:=Trials W α b δ c C) (initialData ha hu.le B n (1/16)) := by
  have hL : Tendsto (fun b => Scales.L b 0) atTop atTop := by simpa using tendsto_exp_atTop
  filter_upwards [first_young ha hu hc h₀ (FirstScale.countExponent α) C m,
    hL.eventually_ge_atTop 2,hL.eventually_ge_atTop U] with b h h₂ hU
  intro l hl N δ
  have hα := zero_lt_one.trans ha
  have hh := FirstScale.waveCount_bounds hα hu h₂
  obtain ⟨hn,hδ,_⟩ := FirstScale.first_amplitude_pos hα hu h₂ (h₀.trans_le hl.1)
  have hn' : 0 < (N:ℝ) := by exact_mod_cast hn
  have hd : δ ≤ 1 := (div_le_one hn').mpr (hl.2.trans (hU.trans hh.2.1))
  have he : δ * N = l := div_mul_cancel₀ _ hn'.ne'
  exact ⟨hn,hδ,hd,he,h hl.1 hn hh.2.2 he hδ hd (by norm_num) le_rfl⟩

end GsqgSingular.PeriodicYoung

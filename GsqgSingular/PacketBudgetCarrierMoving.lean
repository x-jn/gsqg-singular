/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.PacketBudgetTrailingMoving
public import GsqgSingular.PVCommutator
public import GsqgSingular.GraphKernelConcrete

@[expose] public section

/-!
# Extraction on every admissible evolution of the selected wave

The same positive frequency enters the pencil, the first eigenmode,
the moving exponential weight and the terminal data of the evolution.
The finite-range potential uses the Gevrey cutoff of the square kernel.
-/

noncomputable section
namespace GsqgSingular.PacketBudget
open Filter StripTimes Set
open LateGraph (Moving)
open PV.Convolution (taper taper_smooth taper_even taper_mem taper_one taper_zero)
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512

variable {p m : ℕ} {α ε R E c H C : ℝ} {φ : ℝ → ℝ}

theorem taper_window : GraphKernel.Window taper :=
  ⟨taper_smooth,taper_even,taper_mem,
    fun _ h => taper_one (by rwa [Real.norm_eq_abs]),
    fun _ h => taper_zero (by rwa [Real.norm_eq_abs])⟩

/-- All evolved clocks with a given terminal frequency. -/
def EveryClock (l α ε H C E c ω : ℝ) (m p : ℕ) (φ : ℝ → ℝ) (Z : Carrier.Coeff) : Prop :=
  ∀ (P : Moving) (lam B : ℝ → ℝ), TimeChange.Evolution P.a (q l) P.S P.f E lam B →
    P.f = ω → P.r₀ ≤ start l → c * nextScale l ≤ P.h * P.S →
    MovingCommutator P l α ε H C m p φ taper lam Z ∧
    TrailingCommutator P l α ε H C m p φ taper lam Z

set_option maxHeartbeats 650000 in
theorem carrier_moving (s : Band.Scales (α-1) R ε) (hφ : Band.Bump ε φ)
    (hp : 1 ≤ p) (hm : 0 < m) (hH : 0 ≤ H) (hC : 0 ≤ C) (hc : 0 < c) (hE : 0 < E) :
    have _hprob := hφ.probability
    let lo := 3/4 * Band.kc (Band.density φ) (α-1) 0
    0 < lo ∧ lo ≤ R ∧
    ∃ (V c₀ : ℝ) (D : coefficientData) (C₂ C₁ CQ : ℕ → ℕ → ℝ),
      0 < V ∧ 0 < c₀ ∧ (∀ b, ∀ z ∈ Carrier.pairs p, 0 ≤ D b z) ∧
      ∀ᶠ l : ℝ in atTop, ∃ (ω : ℝ) (f : ℝ → ℂ) (Z : Carrier.Coeff),
        ω ∈ Icc lo R ∧
        Carrier.WaveAt α ε R R 1 (nextScale l) V c₀ φ hφ p D C₂ C₁ CQ ω f Z ∧
        EveryClock l α ε H C E c ω m p φ Z := by
  let := hφ.probability
  have hk := Band.kc_pos s hφ.profile le_rfl (Band.Bstar_pos s hφ.profile)
  have hu := Band.kc_lt s hφ.profile le_rfl
  obtain ⟨V,c₀,D,C₂,C₁,CQ,hV,hc₀,hD,hw⟩ := Carrier.wave s hφ hp le_rfl s.Rpos.le
  refine ⟨by positivity,by linarith only [hk,hu],
    V,c₀,D,C₂,C₁,CQ,hV,hc₀,hD,?_⟩
  filter_upwards [tendsto_next.eventually hw,prescribed_commutator s hφ hm hH hC hc hE hD,
    prescribed_trailing hp s hφ hm hH hC hc hE hD] with l hw hcut htrail
  obtain ⟨ω,f,Z,hsol⟩ := hw.2
  refine ⟨ω,f,Z,?_,hsol,?_⟩
  · obtain ⟨_,_,_,ht,_⟩ := hsol
    exact ⟨ht.lower,ht.upper.trans hu.le⟩
  intro P lam B h hf hr hg
  subst ω
  obtain ⟨H₀,_,_,ht,_,_,_,_,_,hZ,hsize,_,hband,hreal,_⟩ := hsol
  have hz (j) : Z j 0 = 0 := by
    by_contra hn
    exact (hband j 0 hn).2.2.1 rfl
  have ht₃ : ∀ s, taper s ≠ 0 → |s| ≤ 1 :=
    fun _ hn => le_of_not_gt fun hy => hn (taper_window.zero _ hy.le)
  exact ⟨hcut P lam B h (ht.upper.trans hu.le) hr hg Z H₀ hZ.regular hz hreal hsize
      taper taper_smooth.continuous.measurable taper_window.bound taper_window.one ht₃,
    htrail P lam B h (ht.upper.trans hu.le) hr hg Z H₀ hZ.regular hz hreal hsize
      taper taper_smooth.continuous.measurable taper_window.bound taper_window.one ht₃⟩

end GsqgSingular.PacketBudget

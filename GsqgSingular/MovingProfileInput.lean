/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.MovingProfileWindow
public import GsqgSingular.FirstProfileMatrix

@[expose] public section

/-!
# The physical input to the stretching step

The wave carries the actual derivative of the square-cutoff velocity.
The projected error R enters the frame recursion separately. Here we
remain at the unperturbed wave, with every constant chosen before the
trial, the strip and the large-scale threshold.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff Topology
namespace GsqgSingular.MovingProfile

open MovingFrame OldField StripTimes PacketBudget TimeChange LaterStretch
open GraphLevel (signedDensity Admissible scalarPath Event)

variable {α R e L Q S lo hi κ D E F T c G β τ f H : ℝ} {φ v : ℝ → ℝ}

def matrix (α l : ℝ) (W : ℝ → Field) (t : ℝ) : Mat :=
  center α (radius α 20 l) (W t)

def wave (α l f : ℝ) (W : ℝ → Field) : FrameChain.Wave :=
  ⟨f,matrix α l W,0⟩

theorem input_of_bounds {A : ℝ → Mat} (hG : 0 ≤ G) (hL : 0 ≤ L)
    (ht : ∀ t ∈ Icc 0 T, traceless (A t)) (hc : ContinuousOn A (Icc 0 T))
    (hs : ∀ t ∈ Icc 0 T, clock T v t ≤ -S →
      FirstStretch.Box (A t-EarlyStretch.base β) (Q*(Q⁻¹)^500))
    (hb : ∀ t ∈ Icc 0 T, clock T v t ∈ Icc (-S) 0 →
      Bounds c G L (Stretch.wave L⁻¹ f (clock T v t)) (A t))
    (hr : FirstStretch.Regular (fun s => A (physical 0 T v s))
      (lateRange τ L) (G*(L⁻¹)^78)) :
    Input T Q L S β c G f τ H v A 0 := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := regular_entries (A := fun s => A (physical 0 T v s))
    (by positivity : 0 ≤ G*(L⁻¹)^78) hr
  refine ⟨⟨ht,?_,hs,fun t h he => (hb t h he).1,
    fun t h he => (hb t h he).2.1,fun t h he => (hb t h he).2.2⟩,
    hc,continuousOn_const,?_,?_,h₁,h₂,h₃,h₄⟩
  · exact fun _ _ => FirstProfile.zero_box (by unfold FirstStretch.error; positivity)
  · intro t _
    simp [traceless]
  · intro r _ z _
    simp only [Pi.zero_apply,sub_self]
    exact FirstProfile.zero_box (by positivity)

/-- The early assumption compares scalars only on the horizontal
footprint of the kernel. The late assumptions specify the graph and
the actual moving carrier. No matrix coefficient is an input. -/
theorem physical_input (ha : 1 < α) (hu : α < 2)
    (s : Band.Scales (α-1) R e) (hp : Band.Bump e φ)
    (hlo : 0 < lo) (hhi : lo ≤ hi) (hκ : 0 < κ) (hD : 0 ≤ D) (hF : 0 ≤ F) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ {c' G τ c₀ E : ℝ}, c' ≤ c → C ≤ G → 0 ≤ τ → 0 < c₀ → 0 ≤ E →
      ∀ᶠ l : ℝ in atTop,
      ∀ {a T H f μ V : ℝ} {v lam B : ℝ → ℝ} {u : ℝ → ℂ} {Z : Event → ℝ}
        {W : ℝ → Field},
        f ∈ Icc lo hi → Band.SmoothWave e φ (α-1) f μ u →
        (∀ y ∈ Band.I e, κ ≤ (u y).re) →
        Change 0 T v → a ∈ Icc 0 T → Change a T v →
        Evolution (clock T v a) (q l) (FirstScale.duration c₀ f (nextScale l))
          f V (lam ∘ physical a T v) B →
        (∀ t ∈ Icc 0 T, Uniform 1 (W t)) → (∀ t ∈ Icc 0 T, Core (W t)) →
        (Continuous fun z : Icc (0:ℝ) T × Point => W z.1.val z.2) →
        Admissible e (Icc a T) (signedDensity φ) Z →
        EqOn W (scalarPath (signedDensity φ) lam Z) (Icc a T) →
        (∀ t ∈ Icc 0 T, clock T v t ≤ -FirstScale.duration c₀ f (nextScale l) →
          ∀ z : Point, |z.1| ≤ radius α 20 l → |W t z-strip φ z| ≤ E*epsilon l^2) →
        (∀ t ∈ Icc a T, clock T v t ∈ Icc (-FirstScale.duration c₀ f (nextScale l)) 0 →
          localGraph α e l D (Icc a T) lam Z u t (amplitude l f (clock T v t))) →
        terminalVariation α l F a T τ v W →
        Input T (q l) (nextScale l) (FirstScale.duration c₀ f (nextScale l))
          (baseSpeed α φ) c' G f τ H v (matrix α l W) 0 := by
  obtain ⟨c,C,hc,hC,hA⟩ := matrix_late ha hu s hp hlo hhi hκ hD
  obtain ⟨K,hK,hB⟩ := matrix_regular ha hu hF
  refine ⟨c,max C K,hc,hC.trans_le (le_max_left _ _),?_⟩
  intro c' G τ c₀ E hc' hG hτ h₀ hE
  have hCG := (le_max_left C K).trans hG
  have hKG := (le_max_right C K).trans hG
  filter_upwards [eventually_gt_atTop (0:ℝ),cutoff_lower ha hu,matrix_early ha hu s hp hE,
    hA,terminal_size h₀ hτ hlo hi] with l hl hd hE' hA' hS'
  intro a T H f μ V v lam B u Z W hf hw hk h hmem h' he hb hcore hcont hz heq herr hlate hvar
  have hL : 0 < nextScale l := Real.rpow_pos_of_pos hl _
  have hh := hS'.2 _ hf
  have hS : 0 ≤ FirstScale.duration c₀ f (nextScale l) :=
    (show 0 ≤ 2*τ*(nextScale l)^40 by positivity).trans hh
  have hs : clock T v a ≤ -FirstScale.duration c₀ f (nextScale l) := by
    linarith only [hS,he.start]
  refine input_of_bounds (hC.le.trans hCG) hL.le
    (fun t ht => center_trace ha hu (small_pos.trans_le hd) (hb _ ht) (hcore _ ht))
    (matrix_continuousOn ha hu hd hb hcore hcont)
    (fun t ht hstart => hE' (hb _ ht) (hcore _ ht) (herr _ ht hstart)) ?_
    (hB hl hd hKG h hmem (hs.trans (neg_le_neg hh)) hb hcore hvar)
  intro t ht hwin
  have ht' := physical_late h hmem hs ht hwin
  have hfreq := terminal_frequency h' hS hlo hf hS'.1 he ht' hwin
  have hr := (amplitude_pos hl f (clock T v t)).le
  have hmax := (PacketBudget.late_range hl (hlo.trans_le hf.1) hwin).2
  rw [← amplitude_eq hl]
  exact (hA' hr hmax (hb _ ht) (hcore _ ht) hz ht' hfreq hw hk (heq ht')
    (hlate _ ht' hwin)).mono hc' hCG hr

end GsqgSingular.MovingProfile
end

/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.MovingProfileDriftField
public import GsqgSingular.MovingProfileClassical

@[expose] public section

/-!
# Time variation from the physical transport residual

The local comparison to the leading mode provides constants
independent of the global time-derivative bound and exterior data.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff Topology
namespace GsqgSingular.MovingProfile

open StripTimes PacketBudget TimeChange LaterStretch OldField EarlyKernel
open GraphLevel (signedDensity scalarPath Admissible Event)
open EarlyProfile (affine)
open StripMollify (Slice)

variable {a T S l α C c P H f t μ B K M e τ D : ℝ}
  {v b χ bstar g φ : ℝ → ℝ} {u : ℝ → ℂ} {Z : Event → ℝ}
  {V : ℝ → Point → Point} {W U F : ℝ → Field}

def timeCost (α B M K : ℝ) := transportCost α (fieldCost B M K) 4

theorem timeCost_pos (ha : 1 < α) (hB : 0 ≤ B) (hM : 0 ≤ M) (hK : 0 ≤ K) :
    0 < timeCost α B M K :=
  transportCost_pos ha (zero_le_one.trans (fieldCost_bounds hB hM hK).1) (by norm_num)

theorem physical_rate (ha : 1 < α) (hu : α < 2) (hp : Band.Bump e φ)
    (hB : 0 ≤ B) (hb : ∀ z, |signedDensity φ z| ≤ B)
    (hL : ∀ z w, |signedDensity φ z-signedDensity φ w| ≤ B*|z-w|)
    (h : Band.SmoothWave e φ (α-1) f μ u) (hj : Band.JetBound e u 1 K)
    (h₂ : H2 a T c C P l χ b bstar)
    (h₀ : Late a T α C l (q l) S f g b bstar v H)
    (hc : 0 < c) (hC : 1 ≤ C) (hP : 1 ≤ P) (hl : 1 ≤ l)
    (hQ : 4*C^2/c ≤ q l) (he : epsilon l^2 ≤ start l)
    (A : Admissible e (Icc a T) (signedDensity φ) Z)
    (hi : UniqueDiffOn ℝ (Icc a T))
    (hlam : ContDiffOn ℝ 1 (TimeChange.freq f T g) (Icc a T)) (ht : t ∈ Icc a T)
    (hwin : clock T v t ∈ Icc (-S) 0) (hM : |TimeChange.freq f T g t| ≤ M)
    (hU : U t = scalarPath (signedDensity φ) (TimeChange.freq f T g) Z t)
    (hs : Slice (U t))
    (hr : amplitude l f (clock T v t) ∈ Icc 0 (start l))
    (hz : footprint α e l (Icc a T) (TimeChange.freq f T g) Z u t (amplitude l f (clock T v t)))
    (hV : ∀ z : Point, ‖z‖ ≤ radius α 20 l → |z.2| ∈ Icc (17/20:ℝ) (23/20) →
      ‖V t z‖ ≤ start l)
    (hres : ∀ z : Point, ‖z‖ ≤ radius α 20 l →
      |F t z + fderiv ℝ (U t) z
        (affine χ bstar t z + V t z + v t • Kd α (radius α 20 l) (U t) z)| ≤ start l) :
    ∀ z : Point, ‖z‖ ≤ radius α 20 l →
      |F t z| ≤ timeCost α B M K*start l*(1+|z.1|)*v t := by
  obtain ⟨hv,hχ,hb'⟩ := speed_window h₂ h₀ hc hC hP hl hQ ht hwin
  have hn : 1 ≤ nextScale l := Real.one_le_rpow hl (by norm_num)
  have hstart := start_range hn
  have hfield := fieldCost_bounds hB ((abs_nonneg _).trans hM) hj.nonneg
  have hh := footprint_field hp A hi hlam ht hB hb hL h hj hn hM hr he hz
  rw [← hU] at hh
  intro z hx
  refine material_bound ha hu (radius_pos _ _ _) hp A.narrow hfield.1
    (fun y => (hb y).trans hfield.2.1) hs.regular hstart hh ((norm_fst_le z).trans hx)
    (by norm_num : (0:ℝ) ≤ 4) (h₀.rescale.pos _ ht).le
    (U := affine χ bstar t z + V t z) ?_ ((hres z hx).trans
      (le_mul_of_one_le_right hstart.1 hv))
  intro hgrad
  have hg := gradient_zone hs hgrad
  exact normalized_drift hv hχ hb' hstart hg.2 (hV z hx hg)

theorem terminal_of_rate (h : Change a T v) (hS : 2*τ*(nextScale l)^40 ≤ S)
    (heq : EqOn W U (Icc a T))
    (hF : ∀ t ∈ Icc a T, clock T v t ∈ Icc (-S) 0 → ∀ z, ‖z‖ ≤ radius α 20 l →
      HasDerivWithinAt (fun x => U x z) (F t z) (Icc a T) t ∧
      |F t z| ≤ D*start l*(1+|z.1|)*v t) :
    terminalVariation α l D a T τ v W := by
  have hh : lateRange τ (nextScale l) ⊆ Icc (-S) 0 := Icc_subset_Icc_left (neg_le_neg hS)
  intro t ht w hw ht' hw' z hz
  rw [heq ht,heq hw,mul_right_comm _ |clock T v t - clock T v w|]
  exact time_difference (g' := fun s => F s z) (g := fun s => U s z)
    h ordConnected_Icc ht hw (hh ht') (hh hw') (fun _ hx hwin => hF _ hx hwin z hz)

/-- The same physical right hand side controls almost-everywhere
variation in the frame iteration and one-sided differentiation
everywhere on the long interval. -/
theorem time_conclusions (ha : 1 < α) (hu : α < 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ {a T S l τ D : ℝ} {v : ℝ → ℝ} {W U F : ℝ → Field},
      0 < l → small ≤ radius α 20 l → 0 ≤ D →
      Change a T v → clock T v a ≤ -S → 2*τ*(nextScale l)^40 ≤ S →
      EqOn W U (Icc a T) →
      (∀ t ∈ Icc a T, Uniform 1 (W t)) → (∀ t ∈ Icc a T, Core (W t)) →
      (∀ t ∈ Icc a T, clock T v t ∈ Icc (-S) 0 → ∀ z, ‖z‖ ≤ radius α 20 l →
        HasDerivWithinAt (fun x => U x z) (F t z) (Icc a T) t ∧
        |F t z| ≤ D*start l*(1+|z.1|)*v t) →
      terminalVariation α l D a T τ v W ∧
      ∀ s ∈ Icc (-S) 0,
        HasDerivWithinAt (fun x => matrix α l W (physical a T v x))
          (response α (radius α 20 l) (clockRate a T v F s)) (Icc (-S) 0) s ∧
        ‖response α (radius α 20 l) (clockRate a T v F s)‖ ≤ C*D*start l := by
  obtain ⟨C,hC,h⟩ := matrix_clock_derivative ha hu
  refine ⟨C,hC,?_⟩
  intro a T S l τ D v W U F hl hd hD H hs hS heq hw hc hF
  have hn : 0 < nextScale l := Real.rpow_pos_of_pos hl _
  have he : 0 ≤ D*start l := mul_nonneg hD (Real.rpow_pos_of_pos hn _).le
  refine ⟨terminal_of_rate H hS heq hF,?_⟩
  intro s hwin
  rw [mul_assoc]
  exact h hd he H hs heq hw hc hF s hwin

end GsqgSingular.MovingProfile
end

/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.MovingProfileWindow
public import GsqgSingular.MovingProfileMaterial

@[expose] public section

/-!
# From the late transport equation to variation of the matrix

Use physical time throughout. A comparison with the clock on a
closed subinterval avoids an extension of the inverse at either end.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff Topology
namespace GsqgSingular.MovingProfile

open OldField EarlyKernel StripTimes PacketBudget TimeChange LaterStretch
open GraphLevel (signedDensity)

variable {α e a T B D F τ t w l : ℝ} {φ v g g' : ℝ → ℝ} {W U : ℝ → Field}

theorem time_difference_forward (h : Change a T v) (ht : t ∈ Icc a T)
    (hw : w ∈ Icc a T) (htw : t ≤ w)
    (hd : ∀ z ∈ Icc t w, HasDerivWithinAt g (g' z) (Icc a T) z)
    (he : ∀ z ∈ Icc t w, |g' z| ≤ D*v z) :
    |g t - g w| ≤ D*|clock T v t-clock T v w| := by
  have hh : Icc t w ⊆ Icc a T := Icc_subset_Icc ht.1 hw.2
  have hc := fun z hz => ((h.derivative z (hh hz)).const_mul D).mono hh
  have h₁ := line_bound
    (F := fun z => D*clock T v z - g z) (F' := fun z => D*v z - g' z) (k := 0)
    (fun z hz => (hc z hz).sub ((hd z hz).mono hh))
    (fun z hz => sub_nonneg.mpr (abs_le.mp (he _ hz)).2)
    (left_mem_Icc.mpr htw) (right_mem_Icc.mpr htw) htw
  have h₂ := line_bound
    (F := fun z => D*clock T v z + g z) (F' := fun z => D*v z + g' z) (k := 0)
    (fun z hz => (hc z hz).add ((hd z hz).mono hh))
    (fun z hz => by linarith only [(abs_le.mp (he _ hz)).1])
    (left_mem_Icc.mpr htw) (right_mem_Icc.mpr htw) htw
  rw [abs_of_nonpos (sub_nonpos.mpr (h.strict.monotoneOn ht hw htw))]
  exact abs_le.mpr ⟨by linarith only [h₁],by linarith only [h₂]⟩

theorem time_difference {J : Set ℝ} (h : Change a T v) (hs : OrdConnected J)
    (ht : t ∈ Icc a T) (hw : w ∈ Icc a T)
    (ht' : clock T v t ∈ J) (hw' : clock T v w ∈ J)
    (hd : ∀ z ∈ Icc a T, clock T v z ∈ J →
      HasDerivWithinAt g (g' z) (Icc a T) z ∧ |g' z| ≤ D*v z) :
    |g t - g w| ≤ D*|clock T v t-clock T v w| := by
  have hh {p q : ℝ} (hp : p ∈ Icc a T) (hq : q ∈ Icc a T)
      (hp' : clock T v p ∈ J) (hq' : clock T v q ∈ J) (hpq : p ≤ q) :
      |g p - g q| ≤ D*|clock T v p-clock T v q| := by
    have hb (z : ℝ) (hz : z ∈ Icc p q) := by
      have hm := Icc_subset_Icc hp.1 hq.2 hz
      exact hd z hm (hs.out hp' hq' ⟨h.strict.monotoneOn hp hm hz.1,
        h.strict.monotoneOn hm hq hz.2⟩)
    exact time_difference_forward h hp hq hpq
      (fun z hz => (hb _ hz).1) (fun z hz => (hb _ hz).2)
  rcases le_total t w with h'|h'
  · exact hh ht hw ht' hw' h'
  · rw [abs_sub_comm,abs_sub_comm (clock T v t)]
    exact hh hw ht hw' ht' h'

theorem start_range (hl : 1 ≤ nextScale l) : start l ∈ Icc 0 1 :=
  ⟨(Real.rpow_pos_of_pos (zero_lt_one.trans_le hl) _).le,
    Real.rpow_le_one_of_one_le_of_nonpos hl (by norm_num)⟩

/-- The equation can be evaluated on the genuinely late profile U.
Only the trace equality is used to transfer the bound to W. -/
theorem transport_variation (ha : 1 < α) (hu : α < 2) (hl : 1 ≤ nextScale l)
    (hp : Band.Bump e φ) (he : e ≤ 1/10) (hB : 1 ≤ B)
    (hb : ∀ y, |signedDensity φ y| ≤ B) (hF : 0 ≤ F)
    (h : Change a T v) (heq : EqOn W U (Icc a T))
    {V : ℝ → Point → Point}
    (hs : ∀ t ∈ Icc a T, clock T v t ∈ lateRange τ (nextScale l) →
      ContDiff ℝ 1 (U t) ∧ nearShear φ (radius α 20 l) (B*start l) (U t))
    (hext : ∀ t ∈ Icc a T, clock T v t ∈ lateRange τ (nextScale l) →
      ∀ z : Point, ‖z‖ ≤ radius α 20 l → fderiv ℝ (U t) z ≠ 0 →
        ‖V t z‖ ≤ F*(1+|z.1|)*v t ∧ |(V t z).2| ≤ F*start l*v t)
    (hd : ∀ t ∈ Icc a T, clock T v t ∈ lateRange τ (nextScale l) →
      ∀ z : Point, ‖z‖ ≤ radius α 20 l →
        DifferentiableWithinAt ℝ (fun s => U s z) (Icc a T) t ∧
        |derivWithin (fun s => U s z) (Icc a T) t +
          fderiv ℝ (U t) z (V t z + v t • Kd α (radius α 20 l) (U t) z)| ≤ start l*v t) :
    terminalVariation α l (transportCost α B F) a T τ v W := by
  intro t ht w hw ht' hw' z hz
  rw [heq ht,heq hw,mul_right_comm _ |clock T v t - clock T v w|]
  refine time_difference (g' := fun x => derivWithin (fun s => U s z) (Icc a T) x)
    (g := fun s => U s z) h ordConnected_Icc ht hw ht' hw' ?_
  intro x hx hx'
  obtain ⟨h₁,h₂⟩ := hs _ hx hx'
  obtain ⟨h₃,h₄⟩ := hd _ hx hx' _ hz
  exact ⟨h₃.hasDerivWithinAt,material_bound ha hu (radius_pos _ _ _) hp he hB hb h₁
    (start_range hl) h₂ ((norm_fst_le z).trans hz) hF (h.pos _ hx).le
    (hext _ hx hx' _ hz) h₄⟩

end GsqgSingular.MovingProfile
end

/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.MovingProfileFootprint
public import GsqgSingular.MovingProfileJoin

@[expose] public section

/-!
# The global packet estimates

In contrast with the central first-order approximation, the global
estimates here are allowed to depend on the exterior constants.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff Topology
namespace GsqgSingular.MovingProfile

open OldField StripTimes PacketBudget TimeChange
open GraphLevel (signedDensity Admissible scalarPath Event bands)

variable {a T S t α e f D E l B : ℝ} {v lam φ : ℝ → ℝ}
  {Z : Event → ℝ} {U W Wb : Path}

/-- The global bounds needed from (pk:graph), in physical variables. -/
def globalPacket (e D l a T S f : ℝ) (v lam : ℝ → ℝ) (Z : Event → ℝ) : Prop :=
  ∀ t ∈ Icc a T, ∀ X,
    let J := Icc a T
    let r := amplitude l f (clock T v t)
    (clock T v t ≤ -S →
      size e lam Z t X (epsilon l^2) ∧ horizontal e J lam Z t X (epsilon l^2)) ∧
    (clock T v t ∈ Icc (-S) 0 →
      size e lam Z t X (D*(r+epsilon l^2)) ∧ horizontal e J lam Z t X (D*(r+epsilon l^2)))

theorem amplitude_range (hl : 0 < l) (hf : 0 < f) (h : Change a T v) (ht : t ∈ Icc a T) :
    amplitude l f (clock T v t) ∈ Icc 0 (start l) := by
  have hn : 0 < nextScale l := Real.rpow_pos_of_pos hl _
  have hc := h.strict.monotoneOn ht (right_mem_Icc.mpr h.start) ht.2
  rw [clock_final] at hc
  exact ⟨(amplitude_pos hl _ _).le,mul_le_of_le_one_right
    (Real.rpow_pos_of_pos hn _).le (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonneg_of_nonpos (div_pos hf (pow_pos hn _)).le hc))⟩

theorem globalPacket.bounds (hg : globalPacket e D l a T S f v lam Z)
    (hl : 0 < l) (hD : 1 ≤ D) (h : Change a T v)
    (ht : t ∈ Icc a T) (X : ℝ) :
    let E := D*(epsilon l^2+amplitude l f (clock T v t))
    size e lam Z t X E ∧ horizontal e (Icc a T) lam Z t X E := by
  have hc := h.strict.monotoneOn ht (right_mem_Icc.mpr h.start) ht.2
  rw [clock_final] at hc
  rcases le_total (clock T v t) (-S) with he|he
  · have h₁ := (hg _ ht X).1 he
    have h₂ := (le_add_of_nonneg_right (a := epsilon l^2)
      (amplitude_pos hl f (clock T v t)).le).trans (le_mul_of_one_le_left
        (add_nonneg (sq_nonneg _) (amplitude_pos hl _ _).le) hD)
    exact ⟨fun y hy => (h₁.1 _ hy).trans h₂,fun y hy => (h₁.2 _ hy).trans h₂⟩
  dsimp only
  rw [add_comm (epsilon l^2)]
  exact (hg _ ht X).2 ⟨he,hc⟩

theorem packet_threshold (D : ℝ) :
    ∀ᶠ l : ℝ in atTop, 2*D*start l ≤ 1 := by
  filter_upwards [tendsto_next.eventually (power_small (2*D)
    (show (-78:ℝ) < 0 by norm_num) zero_lt_one)] with l hl
  rwa [Real.rpow_zero,mul_one] at hl

theorem strip_norm (hp : Band.Bump e φ)
    (hB : 0 ≤ B) (hb : ∀ z, |signedDensity φ z| ≤ B) (x : Point) :
    ‖fderiv ℝ (strip φ) x‖ ≤ B := by
  apply ContinuousLinearMap.opNorm_le_bound _ hB
  intro z
  rw [strip_linear hp,Real.norm_eq_abs,abs_mul,abs_neg]
  exact mul_le_mul (hb _) (norm_snd_le z) (abs_nonneg _) hB

theorem globalPacket.gradient (hg : globalPacket e D l a T S f v lam Z)
    (hl : 0 < l) (hf : 0 < f) (hD : 1 ≤ D) (h : Change a T v)
    (he : epsilon l^2 ≤ start l) (hd : 2*D*start l ≤ 1)
    (hp : Band.Bump e φ) (A : Admissible e (Icc a T) (signedDensity φ) Z)
    (hi : UniqueDiffOn ℝ (Icc a T)) (hlam : ContDiffOn ℝ 1 lam (Icc a T))
    (hB : 0 ≤ B) (hb : ∀ z, |signedDensity φ z| ≤ B)
    (hL : ∀ z w, |signedDensity φ z-signedDensity φ w| ≤ B*|z-w|)
    (ht : t ∈ Icc a T) (x : Point) :
    ‖fderiv ℝ (scalarPath (signedDensity φ) lam Z t) x‖ ≤ 6*B := by
  have h₀ := amplitude_range hl hf h ht
  have hh := hg.bounds hl hD h ht x.1
  have h₁ : D*(epsilon l^2+amplitude l f (clock T v t)) ≤ 1 := by
    linarith only [mul_le_mul_of_nonneg_left (add_le_add he h₀.2) (zero_le_one.trans hD),hd]
  have h₂ : slope e (Icc a T) lam Z t x.1 1 := fun y hy =>
    (A.slope _ ⟨⟨ht,trivial⟩,hy⟩).trans (by norm_num)
  have h₃ := gradient_error hp A hi hlam ht hB hb hL zero_le_one
    (fun y hy => (hh.1 y hy).trans h₁) h₂ (fun y hy => (hh.2 y hy).trans h₁) x.2
  have h₄ : ContDiff ℝ 1 (scalarPath (signedDensity φ) lam Z t) :=
    GraphLevel.slice_smooth (A.W_C1 hi hlam) ht
  change ‖fderiv ℝ (scalarPath (signedDensity φ) lam Z t - strip φ) x‖ ≤ 5 * B * 1 at h₃
  rw [fderiv_sub (h₄.differentiable (by simp) x)
    ((strip_smooth hp).differentiable (by simp) x)] at h₃
  exact (norm_le_norm_sub_add _ (fderiv ℝ (strip φ) x)).trans
    ((add_le_add h₃ (strip_norm hp hB hb x)).trans_eq (by ring))

theorem difference_before (hp : Band.Bump e φ)
    (hB : 0 ≤ B) (hb : ∀ z, |signedDensity φ z| ≤ B)
    (A : Admissible e (Icc a T) (signedDensity φ) Z)
    (hg : globalPacket e D l a T S f v lam Z)
    (h₁ : EqOn W U (Icc 0 a))
    (h₂ : EqOn W (scalarPath (signedDensity φ) lam Z) (Icc a T))
    (hd : ∀ t ∈ Icc 0 a, ∀ z, |U t z-Wb t z| ≤ epsilon l^2)
    (hs : ∀ t ∈ Icc 0 a, ∀ z : Point, |z.1| ≤ radius α 20 l →
      |Wb t z-strip φ z| ≤ epsilon l^2)
    (ht : t ∈ Icc 0 T) (hc : clock T v t ≤ -S)
    (z : Point) (hz : |z.1| ≤ radius α 20 l) :
    |W t z - strip φ z| ≤ (2+2*B)*epsilon l^2 := by
  rcases le_total t a with h|h
  · have hm : t ∈ Icc 0 a := ⟨ht.1,h⟩
    rw [h₁ hm]
    have h₃ := abs_sub_le (U t z) (Wb t z) (strip φ z)
    linarith only [h₃,hd _ hm z,hs _ hm z hz,mul_nonneg hB (sq_nonneg (epsilon l))]
  have hm : t ∈ Icc a T := ⟨h,ht.2⟩
  rw [h₂ hm]
  exact (scalar_small hp A hm hb (sq_nonneg _) ((hg _ hm z.1).1 hc).1).trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_two) (sq_nonneg _))

end GsqgSingular.MovingProfile
end

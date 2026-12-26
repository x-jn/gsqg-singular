/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.MovingProfileCarrier
public import GsqgSingular.MovingProfileVariation

@[expose] public section

/-!
# Uniform bounds on the two footprints of the kernel

The mode approximation on twice the cutoff square yields both the
centre expansion and the perturbative velocity estimate needed to
control its time derivative.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff Topology
namespace GsqgSingular.MovingProfile

open OldField StripTimes PacketBudget
open GraphLevel (signedDensity scalarPath Admissible Event shape bands)

variable {α e B K M l f μ r t : ℝ} {φ lam : ℝ → ℝ} {I : Set ℝ}
  {u : ℝ → ℂ} {Z : Event → ℝ}

def footprint (α e l : ℝ) (I : Set ℝ) (lam : ℝ → ℝ) (Z : Event → ℝ)
    (u : ℝ → ℂ) (t r : ℝ) : Prop :=
  ∀ X, |X| ≤ 2*radius α 20 l → carrierError e I lam Z u t X r
    (nextScale l^(-75:ℝ)*r + epsilon l^2)

theorem perturbation_small (ha : 1 < α) (hu : α < 2) :
    ∀ᶠ l : ℝ in atTop, epsilon l^2 ≤ start l := by
  filter_upwards [matrix_small ha hu zero_lt_one 1,
    neg_power_small zero_lt_one zero_lt_one zero_lt_one 78] with l h₁ h₂
  rw [one_mul] at h₁
  rw [one_mul,one_mul] at h₂
  have hd := radius_pos α 20 l
  exact (le_add_of_nonneg_right (by positivity)).trans (h₁.trans h₂)

theorem footprint_estimate (he : 0 < e) (he' : e ≤ 1/10)
    (h : Band.SmoothWave e φ (α-1) f μ u) (hj : Band.JetBound e u 1 K)
    (hl : 1 ≤ nextScale l) (hM : |lam t| ≤ M) (hr : 0 ≤ r)
    (hz : footprint α e l I lam Z u t r) :
    localGraph α e l (localCost M K) I lam Z u t r ∧
    ∀ X, |X| ≤ 2*radius α 20 l →
      size e lam Z t X (localCost M K*(r+epsilon l^2)) ∧
      slope e I lam Z t X (localCost M K*(r+epsilon l^2)) ∧
      horizontal e I lam Z t X (localCost M K*(r+epsilon l^2)) := by
  have h₀ := zero_lt_one.trans_le hl
  have hE : 0 ≤ nextScale l^(-75:ℝ)*r+epsilon l^2 := by positivity
  have hη : nextScale l^(-75:ℝ)*r+epsilon l^2 ≤ r+epsilon l^2 :=
    add_le_add (mul_le_of_le_one_left hr
      (Real.rpow_le_one_of_one_le_of_nonpos hl (by norm_num))) le_rfl
  have hh := fun X hx => carrier_norm he he' h hj hM hr (sq_nonneg _) hη (hz X hx)
  refine ⟨?_,hh⟩
  intro X hx
  have hx' : |X| ≤ 2*radius α 20 l := by linarith only [hx,radius_pos α 20 l]
  refine ⟨(hh X hx').1,(hh X hx').2.1,?_⟩
  intro y hy
  exact (hz _ hx' _ hy).1.trans (le_mul_of_one_le_left hE
    (localCost_ge ((abs_nonneg _).trans hM) hj.nonneg))

def fieldCost (B M K : ℝ) := 1+B+10*B*localCost M K

theorem fieldCost_bounds (hB : 0 ≤ B) (hm : 0 ≤ M) (hk : 0 ≤ K) :
    1 ≤ fieldCost B M K ∧ B ≤ fieldCost B M K ∧ 10*B*localCost M K ≤ fieldCost B M K := by
  have hh := zero_le_one.trans (localCost_ge hm hk)
  unfold fieldCost
  have hn : 0 ≤ 10*B*localCost M K := by positivity
  exact ⟨by linarith only [hn,hB],by linarith only [hn],by linarith only [hB]⟩

theorem nearShear_mono {d a b : ℝ} {g : Field} (h : nearShear φ d a g)
    (hab : a ≤ b) : nearShear φ d b g :=
  fun z hz => ⟨(h z hz).1.trans hab,(h z hz).2.trans hab⟩

theorem footprint_field (hp : Band.Bump e φ)
    (A : Admissible e I (signedDensity φ) Z) (hi : UniqueDiffOn ℝ I)
    (hlam : ContDiffOn ℝ 1 lam I) (ht : t ∈ I)
    (hB : 0 ≤ B) (hb : ∀ z, |signedDensity φ z| ≤ B)
    (hL : ∀ z w, |signedDensity φ z-signedDensity φ w| ≤ B*|z-w|)
    (h : Band.SmoothWave e φ (α-1) f μ u) (hj : Band.JetBound e u 1 K)
    (hl : 1 ≤ nextScale l) (hM : |lam t| ≤ M) (hr : r ∈ Icc 0 (start l))
    (he : epsilon l^2 ≤ start l) (hz : footprint α e l I lam Z u t r) :
    nearShear φ (radius α 20 l) (fieldCost B M K*start l)
      (scalarPath (signedDensity φ) lam Z t) := by
  have hs := (footprint_estimate A.positive A.narrow h hj hl hM hr.1 hz).2
  have hm := (abs_nonneg _).trans hM
  have hk := hj.nonneg
  have hD := zero_le_one.trans (localCost_ge hm hk)
  have h₁ := fieldCost_bounds hB hm hk
  have h₂ : 0 ≤ localCost M K*(r+epsilon l^2) :=
    mul_nonneg hD (add_nonneg hr.1 (sq_nonneg _))
  refine nearShear_mono (near_of_graph hp A hi hlam ht hB hb hL h₂ hs) ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h₁.2.2 (hr.1.trans hr.2))
  linarith only [mul_le_mul_of_nonneg_left (add_le_add hr.2 he)
    (by positivity : 0 ≤ 5*B*localCost M K)]

end GsqgSingular.MovingProfile
end

/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.OldFieldTrial
public import GsqgSingular.OldFieldProfile
public import GsqgSingular.OldFieldEigenJet
public import GsqgSingular.FirstProfileScales

@[expose] public section

/-!
# A whole transition on a finite row

The measured scalar enters through the actual energy test. Before
the wave interval we allow an arbitrary scalar approximation to the
fixed bump. In the wave interval the level representation and its
displacement error need hold only on the comparison square.
-/

noncomputable section
open Real Set Filter
namespace GsqgSingular.OldField
open GraphLevel FirstProfile LayerScale Scales FrameChain MovingFrame
open TrialUpdate (Trials)
open Causal.Observed (speed matrix comparison)
open GraphKernel (firstWave)

variable {α e f μ r s E L₀ K B : ℝ} {φ lam : ℝ → ℝ}
  {I : Set ℝ} {Z : Event → ℝ} {u : ℝ → ℂ} {P : Field}

def graphCost (B K E r : ℝ) := 8*B*E + (64*B*K+32*B)*r^2

theorem graph_window (hp : Band.Bump e φ) (A : Admissible e I (signedDensity φ) Z)
    (ht : s ∈ I) (h : Band.SmoothWave e φ (α-1) f μ u) (hj : Band.JetBound e u 1 K)
    (hB : 0 ≤ B) (hE : 0 ≤ E) (hr : 0 ≤ r) (hr' : r*(8*K) ≤ 1/2)
    (hb : ∀ y, |signedDensity φ y| ≤ B)
    (hd : ∀ y z, |signedDensity φ y - signedDensity φ z| ≤ B*|y-z|)
    (hL : 4 ≤ L₀)
    (hP : EqOn P (slice (GraphLevel.W (signedDensity φ) lam Z) s) (GlobalEnergy.box L₀))
    (hm : ∀ X : ℝ, |X| ≤ L₀ → ∀ y ∈ bands e,
      |Z ((s,lam s*X),y) - r*firstWave u (lam s*X,y)| ≤ E) :
    Plateau L₀ P ∧ ∀ z ∈ Metric.closedBall (0:Point) L₀,
      |P z - strip φ z - r*harmonic (lam s) (signedDensity φ) u z| ≤ graphCost B K E r := by
  rw [← test_box] at hP
  constructor
  · intro z hx hy
    have hz : z ∈ Metric.closedBall (0:Point) L₀ := by
      rw [mem_closedBall_zero_iff,Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]
      exact max_le hx (hy.trans (by linarith))
    rw [hP hz]
    exact (graph_flat A (normalized hp A.narrow) ht lam L₀).2 z hx hy
  · intro z hz
    rw [hP hz]
    have hx := (norm_fst_le z).trans (mem_closedBall_zero_iff.mp hz)
    exact graph_mode_error hp A ht h hj hB hB hE hr hr' hb hd lam z (hm z.1 hx)

def Tested (e : ℝ) (φ : ℝ → ℝ) (u : ℝ → ℂ) (l r E : ℝ) (P : Field) (L₀ : ℝ) : Prop :=
  (r = 0 ∧ Plateau L₀ P ∧ ∀ z ∈ GlobalEnergy.box L₀, |P z - strip φ z| ≤ E) ∨
  ∃ (I : Set ℝ) (s : ℝ) (Z : Event → ℝ), s ∈ I ∧ Admissible e I (signedDensity φ) Z ∧
    EqOn P (slice (GraphLevel.W (signedDensity φ) (fun _ => l) Z) s) (GlobalEnergy.box L₀) ∧
    ∀ X : ℝ, |X| ≤ L₀ → ∀ y ∈ bands e,
      |Z ((s,l*X),y) - r*firstWave u (l*X,y)| ≤ E

theorem Tested.bound {l : ℝ} (ht : Tested e φ u l r E P L₀)
    (hp : Band.Bump e φ) (h : Band.SmoothWave e φ (α-1) f μ u) (hj : Band.JetBound e u 1 K)
    (hB : 0 ≤ B) (hE : 0 ≤ E) (hr : 0 ≤ r) (hr' : r*(8*K) ≤ 1/2)
    (hb : ∀ y, |signedDensity φ y| ≤ B)
    (hd : ∀ y z, |signedDensity φ y - signedDensity φ z| ≤ B*|y-z|)
    (hL : 4 ≤ L₀) :
    Plateau L₀ P ∧ ∀ z ∈ Metric.closedBall (0:Point) L₀,
      |P z - strip φ z - r*harmonic l (signedDensity φ) u z| ≤ E + graphCost B K E r := by
  rcases ht with ⟨rfl,hP,hz⟩|⟨I,s,Z,hs,A,hP,hm⟩
  · refine ⟨hP,fun z hmem => ?_⟩
    rw [zero_mul,sub_zero]
    exact (hz z (by rwa [← test_box])).trans (le_add_of_nonneg_right
      (by unfold graphCost; have := hj.nonneg; positivity))
  · obtain ⟨h₀,h₁⟩ := graph_window hp A hs h hj hB hE hr hr' hb hd hL hP hm
    exact ⟨h₀,fun z hz => (h₁ z hz).trans (le_add_of_nonneg_left hE)⟩

variable {c m : ℝ}

theorem transition (ha : 1 < α) (hu : α < 2) (hc : 0 < c) (hm : 1 ≤ m)
    (he : 0 < e) (he' : e ≤ 1/10) (hp : Band.Bump e φ)
    (C C' P K : ℝ) (p : ℕ) :
    ∃ N Y : ℝ, 0 < N ∧ 0 < Y ∧ Shear 1 (strip φ) ∧ ∀ᶠ b : ℝ in atTop,
      ∀ first : ℝ, 0 < first → Scales.L b 0 ^ (-P) ≤ first ^ α →
      ∀ (Ω : ℕ → Schauder.Window) (z : Trials Ω α b first c C) (B : ℝ) (n : ℕ)
        (y : ℕ → Stage b) {c' R S J : ℝ} {W : ℕ → Path},
        Growth b c' C' n (lengths y) →
        (∀ j ≤ n, Schauder.amplitude z j = amplitude α b first (lengths y) j) →
        S ≤ T b → 1 ≤ R → RecoveryEnergy.Bounds ha hu B S J m n z y W →
        ∀ i, i+1 ≤ n → PlateauPrefix ha hu B n z y (i+1) R S → ∀ t ∈ Icc 0 S,
        let q := Q b (i+1)
        let δ := width b first (lengths y) (i+1) t
        let ν := rate α b (lengths y) (i+1) t
        let M := (y i).M t
        ∀ {V : Point → Point} {u : ℝ → ℂ} {f μ l r E : ℝ},
        ‖matrix ha hu.le B (T_pos b) n z i t - M‖ ≤ 2*FirstStretch.error (Scales.L b i) →
        (V = speed ha hu.le B (T_pos b) n z (i+1) t ∨ V = rowVelocity ha hu B n z y (i+1) t) →
        Band.SmoothWave e φ (α-1) f μ u → Band.JetBound e u 1 K →
        Measurable (W i t) → (∀ x, W i t x ∈ Icc 0 1) →
        0 ≤ r → r ≤ 1 → r*(8*K) ≤ 1/2 → 0 ≤ E →
        Tested e φ u l r E (W i t) (comparison α b i) →
        let U := scaled δ ((y i).F.e t) M V
        let G := harmonic l (signedDensity φ) u
        let loss := (q⁻¹)^510 + ν*N*(E+r^2)
        Harmonic Y l G ∧ |β₁ α G - β₁ α (harmonic f (signedDensity φ) u)| ≤ N*|l-f| ∧
        ∀ x : Point, ‖x‖ ≤ q^p → |x.2| ≤ 1/4 →
          ‖U x - ν • (safe α (strip φ) x + r • safe α G x)‖ ≤ loss ∧
          ‖fderiv ℝ U x - ν • (fderiv ℝ (safe α (strip φ)) x +
            r • fderiv ℝ (safe α G) x)‖ ≤ loss := by
  obtain ⟨A,hA,hb,hd⟩ := FirstProfile.density_bounds hp
  obtain ⟨F,hF,hfreq⟩ := eigen_frequency ha
  obtain ⟨D,hD,hdef⟩ := trial_defect ha hu hc hm C C' P (A*4) p
  let N := F*(A*4)+D*(1+8*A+64*A*|K|+32*A)
  have hN : 0 < N := by unfold N; positivity
  have hs := strip_shear hp he'
  have A₀ : Admissible e univ (signedDensity φ) 0 :=
    admissible_of_bump hp he he' contDiffOn_const (by intro w _; norm_num [Pi.zero_def])
  refine ⟨N,A*4,hN,by positivity,hs,?_⟩
  filter_upwards [hdef,eventually_profile_length ha hu] with b h hL
  intro first hf hfloor Ω z B n y c' R S J W hg ham hS hR hh i hi hπ t ht q δ ν M V u f μ l
    r E hM hV hw hj hP hP' hr hr' hrK hE htest U G loss
  have hG := harmonic_at A₀ hw hb l
  refine ⟨hG,?_,?_⟩
  · refine (hfreq A₀ hw hb l).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (by positivity : 0 ≤ D*(1+8*A+64*A*|K|+32*A))) (abs_nonneg _)
  obtain ⟨h₀,h₁⟩ := htest.bound hp hw hj hA.le hE hr hrK hb hd (hL i)
  have hprof := trial_profile hf hS hi ht (hL i) hπ hh hP hP' h₀
  have hK := hj.nonneg
  have hξ : 0 ≤ E + graphCost A K E r := by unfold graphCost; positivity
  have hν : 0 ≤ ν := by
    have ht' := Icc_subset_Icc_right hS ht
    rw [show ν = _ from (row_clock hf hg ham hi ht').symm]
    exact mul_nonneg ((lower_pos hf).le.trans (z.2 (i+1)).property.1)
      (Real.rpow_nonneg hprof.scale.le _)
  have hcost : (q⁻¹)^510 + ν*D*(E + graphCost A K E r) ≤ loss := by
    unfold loss
    refine add_le_add le_rfl ?_
    rw [mul_assoc ν,mul_assoc ν]
    refine mul_le_mul_of_nonneg_left ?_ hν
    unfold N graphCost
    rw [abs_of_nonneg hK]
    linarith only [show 0 ≤ D*(1+8*A)*r^2 by positivity,
      show 0 ≤ D*(64*A*K+32*A)*E by positivity,show 0 ≤ F*(A*4)*(E+r^2) by positivity]
  intro x hx hy
  obtain ⟨hv,hj'⟩ := h first hf hfloor Ω z B n y hg ham hS hR i hi
    (hπ.mono (Nat.le_succ _)) t ht hM hV hprof hs.toUniform hG.toUniform
    ((abs_of_nonneg hr).trans_le hr') hξ h₁ x hx hy
  exact ⟨hv.trans hcost,hj'.trans hcost⟩

end GsqgSingular.OldField
end

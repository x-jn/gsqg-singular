/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.WeightedStepInverse
public import GsqgSingular.WeightedStepContinuity
public import GsqgSingular.PropagatorSourceControl

@[expose] public section

/-!
# The linear map from the capped source space

All assertions involving the infimum are restricted to the domain of
summable admissible controls. The infimum is attained. The estimate
uses the full source, while its response is projected.
-/

noncomputable section
namespace GsqgSingular.WeightedStep

open Set Filter MeasureTheory Propagator Hyperplane Horizontal.VerticalJet
open Horizontal.Capped (Grid)
open Band (Scales density)
open FirstScale (growth duration)
open scoped Topology

variable {α ε R L K P f Q S H C s D k a i : ℝ} {φ : ℝ → ℝ} {M b c : ℕ}
    {A : ℕ → ℝ} {w : StripProfile α ε φ} {σ : Scales (α-1) R ε}

theorem capped_iff (hk : |k| ≤ K) {N : Course ε M s} :
    CappedSource w K L P f Q S H b c k a i A N ↔
      MovingSource w L P f Q S H b c k a i A N := by
  simp only [CappedSource,MovingSource,movingJ,earlyWeight,min_eq_left hk]

variable (w σ)
    (G : Grid) (K : ℝ) (F : Family ε M s) (N N' : ℤ → Course ε M s)

def MassEstimate (L P f Q S H D C : ℝ) (b c : ℕ) : Prop :=
  let X := latticePath G K F N (-(Q^2))
  Summable (fun j => movingMass w σ L P f Q S H b c (G.freq j) (X j)) ∧
    (∑' j, movingMass w σ L P f Q S H b c (G.freq j) (X j)) ≤
      C * sourceNorm w K L P f Q S H D b c G N

theorem mass_difference
    (hsub : ∀ k X Y, F k (X-Y) = F k X - F k Y)
    (h : MassEstimate w σ G K F (N-N') L P f Q S H D C b c) :
    let X := latticePath G K F N (-(Q^2))
    let X' := latticePath G K F N' (-(Q^2))
    Summable (fun j => movingMass w σ L P f Q S H b c (G.freq j) (X j - X' j)) ∧
    (∑' j, movingMass w σ L P f Q S H b c (G.freq j) (X j - X' j)) ≤
      C * sourceNorm w K L P f Q S H D b c G (N-N') := by
  unfold MassEstimate at h
  dsimp only at h ⊢
  simpa only [lattice_sub G K F N N' hsub] using h

variable [IsProbabilityMeasure (density φ)]

set_option maxHeartbeats 1200000 in
theorem moving_inverse (M : ℕ) (E : ℝ) (b : ℕ) (hb : 30*⌈E⌉₊+200 ≤ b) :
    ∃ C > 0, ∀ᶠ L : ℝ in atTop, ∀ {f : ℝ},
      Tuned (density φ) (α-1) R (scaleMu L) f →
      ∃ (U : ℝ → Graph (density φ) →L[ℝ] Graph (density φ)) (Y : ℝ → Graph (density φ)),
      ∀ {s c₀ : ℝ} {lam B : ℝ → ℝ}, c₀ ∈ Ioc (0:ℝ) 1 →
      ∀ hT : TimeChange.Evolution s (scaleQ L) (duration c₀ f L) f E lam B,
      let Q := scaleQ L
      let S := duration c₀ f L
      let H := growth f L
      let D := Q^(earlyExp E b)
      let T := clockSchedule hT (scaleQ_pos L)
      ∃ F : Family ε M s,
        SelectedAt w σ T U Y L f S F ∧
        (∀ k X Y, F k (X-Y) = F k X - F k Y) ∧
        (∀ k N, EvenPotential N → OddCoefficient (F k N)) ∧
        (∀ k N, 7/2 < |k| → extend (F k N) s = 0) ∧
        (∀ (G : Grid) (K : ℝ) (N : ℤ → Course ε M s),
          (∀ j, IsResponse w T (G.freq j) ((labels G K).indicator N j) (projected G K F N j)) ∧
          (∀ j, 7/2 < |G.freq j| → extend (projected G K F N j) s = 0) ∧
          ∀ {c : ℕ} {P : ℝ},
            movingFloor α E M b ≤ c → P ∈ Icc 1 (L^20) → 0 ≤ K →
            (sourcePrices w K L P f Q S H D b c G N).Nonempty →
            MassEstimate w σ G K F N L P f Q S H D C b c ∧
            Summable (tailMass G K N) ∧
            (∑' j, tailMass G K N j) ≤ Q^(discardPower α M b c) *
              Real.exp (-(baseRadius f P / 2 * K)) * sourceNorm w K L P f Q S H D b c G N) := by
  obtain ⟨C,hC,hl⟩ := moving_lattice w σ M E b hb
  refine ⟨C,hC,?_⟩
  filter_upwards [hl,discard_clock (w := w) σ E] with L hi hd
  intro f hf
  obtain ⟨U,Y,hf'⟩ := hi hf
  refine ⟨U,Y,?_⟩
  intro s c₀ lam B hc₀ hT Q S H D T
  obtain ⟨F,he,hi',hsub,hb',ho,h₀,hz,hst⟩ := hf' hc₀ hT
  refine ⟨F,⟨he,hi',hb',h₀⟩,hsub,ho,hz,?_⟩
  intro G K N
  obtain ⟨hep,hzp,hp⟩ := hst G K N
  refine ⟨hep,hzp,?_⟩
  intro c P hc hP hK hn
  have hscale : DiscardScale L P f Q S H s D := by
    simpa only [Q,S,H,D,Hyperplane.growth_eq] using hd hf hc₀ hP.1 hT (earlyExp E b)
  refine ⟨?_,ev_discard hscale hK hn⟩
  obtain ⟨a,i,A,ha,_,hs,heq⟩ := sourceNorm_least hscale hn
  unfold MassEstimate
  rw [heq]
  exact hp hc hP (fun j => (ha j).1) hs (fun j hj => (capped_iff hj.2).mp (ha j))

variable {I : Type*} {l : Filter I} {s' δ' : I → ℝ} {δ : ℝ}

theorem source_continuity
    (F' : ∀ i, Family ε M (s' i)) (N' : ∀ i, ℤ → Course ε M (s' i))
    {T : Schedule s 0 δ} (T' : ∀ i, Schedule (s' i) 0 (δ' i))
    {U : ℝ → Graph (density φ) →L[ℝ] Graph (density φ)} {Y : ℝ → Graph (density φ)}
    (hd : DiscardScale L P f Q S H s D) (hd' : ∀ i, DiscardScale L P f Q S H (s' i) D)
    (hK : 0 ≤ K)
    (hlam : TendstoUniformlyOn (fun i => extendLeft (s' i) (T' i).lam)
      (extendLeft s T.lam) l (Icc (-(Q^2)) 0))
    (hshear : TendstoUniformlyOn (fun i => extendLeft (s' i) (T' i).shear)
      (extendLeft s T.shear) l (Icc (-(Q^2)) 0))
    (hu : Tendsto s' l (𝓝 s))
    (h : SelectedAt w σ T U Y L f S F)
    (h' : ∀ i, SelectedAt w σ (T' i) U Y L f S (F' i))
    (hN : ∀ i, (sourcePrices w K L P f Q S H D b c G
      (fun j => common (s' i) (N j) - N' i j)).Nonempty)
    (ht : Tendsto (fun i => sourceNorm w K L P f Q S H D b c G
      (fun j => common (s' i) (N j) - N' i j)) l (𝓝 0)) :
    let X := latticePath G K F N (-(Q^2))
    let X' := fun i => latticePath G K (F' i) (N' i) (-(Q^2))
    LatticeLimit w G K F F' N N' (-(Q^2)) l ∧
    (∀ i, Summable (fun j => movingMass w σ L P f Q S H b c (G.freq j) (X' i j - X j))) ∧
      Tendsto (fun i => ∑' j,
        movingMass w σ L P f Q S H b c (G.freq j) (X' i j - X j)) l (𝓝 0) := by
  have hs : s ∈ Icc (-(Q^2)) 0 :=
    ⟨hd.start.1,hd.start.2.trans (neg_nonpos.mpr hd.duration.le)⟩
  have hs' (i : I) : s' i ∈ Icc (-(Q^2)) 0 :=
    ⟨(hd' i).start.1,(hd' i).start.2.trans (neg_nonpos.mpr hd.duration.le)⟩
  have hg := sourceNorm_distance_tendsto (F := N) (F' := N') hd' hK hu hN ht
  have hm := projected_convergence w σ G K F F' N N' T' hs hs' hlam hshear hu
    (fun j _ => hg j) h h'
  exact ⟨hm,ev_cont_lattice w σ G K F F' N N' P f S b c hd.large
    (zero_lt_two.trans_le hd.scale) hd.growth hm⟩

end GsqgSingular.WeightedStep


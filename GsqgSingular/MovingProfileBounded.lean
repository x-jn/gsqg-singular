/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.MovingProfileRegion
public import GsqgSingular.MovingProfilePacket

@[expose] public section

/-!
# From the packet norm to the physical tests

The horizontal derivative of the rescaled graph includes λ. The
vertical derivative uses its true label. On the central rectangle
only values and first derivatives at the indicated point are used.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff Topology
namespace GsqgSingular.MovingProfile

open StripTimes PacketBudget TimeChange
open GraphLevel (bands shape Event Admissible unique_bands)
open GraphLevel.Estimates (Bounded domain rescale)
open GraphKernel (firstWave firstWave_smooth)

variable {α e l t E X y r a T D S f L : ℝ} {u : ℝ → ℂ} {p lam v : ℝ → ℝ}
  {Z : Event → ℝ} {I : Set ℝ} {g : Field}

theorem norm_rows (he : 0 < e) (hy : y ∈ bands e)
    (hb : ∀ j ≤ 1, ‖iteratedFDerivWithin ℝ j g (domain e) (X,y)‖ ≤ E) :
    |g (X,y)| ≤ E ∧ |fderivWithin ℝ g (domain e) (X,y) (0,1)| ≤ E ∧
    |fderivWithin ℝ g (domain e) (X,y) (1,0)| ≤ E := by
  have hu : UniqueDiffOn ℝ (domain e) := uniqueDiffOn_univ.prod (unique_bands he)
  have h₀ := hb 0 (by decide)
  have h₁ := hb 1 le_rfl
  rw [norm_iteratedFDerivWithin_zero,Real.norm_eq_abs] at h₀
  rw [norm_iteratedFDerivWithin_one _ (hu (X,y) ⟨trivial,hy⟩)] at h₁
  have hm (z : Point) (hz : ‖z‖ = 1) : |fderivWithin ℝ g (domain e) (X,y) z| ≤ E :=
    ((fderivWithin ℝ g (domain e) (X,y)).le_opNorm z).trans
      (by rw [hz,mul_one]; exact h₁)
  exact ⟨h₀,hm _ (by simp [Prod.norm_def]),hm _ (by simp [Prod.norm_def])⟩

theorem rescale_rows (A : Admissible e I p Z) (ht : t ∈ I)
    (hy : y ∈ bands e) (X L : ℝ) :
    let D := fderivWithin ℝ (rescale Z t L) (domain e) (X,y)
    let F := fderivWithin ℝ Z (shape I (bands e)) ((t,L*X),y)
    DifferentiableWithinAt ℝ (rescale Z t L) (domain e) (X,y) ∧
    D (0,1) = F ((0,0),1) ∧ D (1,0) = L*F ((0,1),0) := by
  let z : Point := (X,y)
  let Q := fun q : Point => ((t,L*q.1),q.2)
  have hz : z ∈ domain e := ⟨trivial,hy⟩
  have hu : UniqueDiffOn ℝ (domain e) := uniqueDiffOn_univ.prod (unique_bands A.positive)
  have hm : MapsTo Q (domain e) (shape I (bands e)) :=
    fun _ h => ⟨⟨ht,trivial⟩,h.2⟩
  have d := hasFDerivWithinAt_id (𝕜 := ℝ) (s := domain e) z
  have hd := (A.smooth.differentiableOn one_ne_zero _ (hm hz)).hasFDerivWithinAt.comp z
    (((hasFDerivAt_const t z).hasFDerivWithinAt.prodMk (d.fst.const_smul L)).prodMk d.snd) hm
  intro D F
  refine ⟨hd.differentiableWithinAt,?_⟩
  change fderivWithin ℝ (Z ∘ Q) (domain e) z (0,1) = _ ∧
    fderivWithin ℝ (Z ∘ Q) (domain e) z (1,0) = _
  rw [hd.fderivWithin (hu z hz)]
  have he : F ((0,L),0) = L*F ((0,1),0) := by
    rw [show (((0,L),0) : Event) = L • (((0,1),0) : Event) by simp,map_smul,smul_eq_mul]
  simpa [Q,z,F] using And.intro (rfl : F ((0,0),1) = _) he

theorem harmonic_rows (hu : ContDiff ℝ ∞ u) (he : 0 < e) (hy : y ∈ bands e)
    (X L r : ℝ) :
    let G := fun z : Point => r*firstWave u (L*z.1,z.2)
    let D := fderivWithin ℝ G (domain e) (X,y)
    DifferentiableWithinAt ℝ G (domain e) (X,y) ∧
    D (0,1) = r*deriv (fun z => firstWave u (L*X,z)) y ∧
    D (1,0) = r*(L*deriv (fun z => firstWave u (z,y)) (L*X)) := by
  have hj : UniqueDiffOn ℝ (domain e) := uniqueDiffOn_univ.prod (unique_bands he)
  let z : Point := (X,y)
  let Q := fun q : Point => (L*q.1,q.2)
  have hz : z ∈ domain e := ⟨trivial,hy⟩
  have h := ((firstWave_smooth hu).differentiable (by simp) (Q z)).hasFDerivAt
  have d := hasFDerivAt_id (𝕜 := ℝ) z
  have hd := (h.comp z ((d.fst.const_smul L).prodMk d.snd)).const_smul r
  have hY := (h.comp_hasDerivAt y ((hasDerivAt_const y (L*X)).prodMk
    (hasDerivAt_id' y))).deriv
  have hX := (h.comp_hasDerivAt (L*X) ((hasDerivAt_id' (L*X)).prodMk
    (hasDerivAt_const (L*X) y))).deriv
  intro G D
  have hd' := hd.hasFDerivWithinAt.fderivWithin (hj z hz)
  refine ⟨hd.differentiableAt.differentiableWithinAt,?_⟩
  let F := fderiv ℝ (firstWave u) (Q z)
  change deriv (fun q => firstWave u (L*X,q)) y = F (0,1) at hY
  change deriv (fun q => firstWave u (q,y)) (L*X) = F (1,0) at hX
  have hh : F (L,0) = L*F (1,0) := by
    rw [show ((L,0) : Point) = L • ((1,0) : Point) by simp,map_smul,smul_eq_mul]
  have hD : D = _ := hd'
  rw [hD,hY,hX]
  simpa [Q,F,z] using And.intro (rfl : r*F (0,1) = _) (congrArg (r*·) hh)

theorem packet_bound {m : ℕ} (A : Admissible e I p Z) (ht : t ∈ I)
    (hm : 1 ≤ m) (h : Bounded (domain e) m E (rescale Z t (lam t))) (X : ℝ) :
    size e lam Z t X E ∧ horizontal e I lam Z t X E := by
  have hh (y) (hy : y ∈ bands e) := norm_rows (g := rescale Z t (lam t)) (X := X)
    A.positive hy (fun j hj => h.bound j (hj.trans hm) _ ⟨trivial,hy⟩)
  refine ⟨fun y hy => (hh _ hy).1,?_⟩
  intro y hy
  rw [← (rescale_rows A ht hy X (lam t)).2.2]
  exact (hh _ hy).2.2

theorem footprint_of_bound (A : Admissible e I p Z) (ht : t ∈ I)
    (hu : ContDiff ℝ ∞ u)
    (h : ∀ j ≤ 1, ∀ z ∈ domain e, |z.1| ≤ 2*radius α 20 l →
      ‖iteratedFDerivWithin ℝ j (carrierRemainder Z t (lam t) r u) (domain e) z‖ ≤
        nextScale l^(-75:ℝ)*r+epsilon l^2) :
    footprint α e l I lam Z u t r := by
  have hj : UniqueDiffOn ℝ (domain e) := uniqueDiffOn_univ.prod (unique_bands A.positive)
  intro X hx y hy x F
  have hz : (X,y) ∈ domain e := ⟨trivial,hy⟩
  have hb := norm_rows A.positive hy (fun j hj' => h j hj' (X,y) hz hx)
  obtain ⟨hZ,hyZ,hxZ⟩ := rescale_rows A ht hy X (lam t)
  obtain ⟨hU,hyU,hxU⟩ := harmonic_rows hu A.positive hy X (lam t) r
  rw [carrierRemainder,fderivWithin_sub (hj _ hz) hZ hU] at hb
  have hv := hb.2.1
  have hh := hb.2.2
  change |fderivWithin ℝ (rescale Z t (lam t)) (domain e) (X,y) (0,1) -
    fderivWithin ℝ (fun z : Point => r * firstWave u (lam t*z.1,z.2))
      (domain e) (X,y) (0,1)| ≤ _ at hv
  change |fderivWithin ℝ (rescale Z t (lam t)) (domain e) (X,y) (1,0) -
    fderivWithin ℝ (fun z : Point => r * firstWave u (lam t*z.1,z.2))
      (domain e) (X,y) (1,0)| ≤ _ at hh
  rw [hyZ,hyU] at hv
  rw [hxZ,hxU] at hh
  exact ⟨hb.1,hv,hh⟩

theorem global_of_bound {m : ℕ} (A : Admissible e (Icc a T) p Z) (hm : 1 ≤ m)
    (h₀ : ∀ t ∈ Icc a T, clock T v t ≤ -S →
      Bounded (domain e) m (epsilon l^2) (rescale Z t (lam t)))
    (h₁ : ∀ t ∈ Icc a T, clock T v t ∈ Icc (-S) 0 →
      Bounded (domain e) m (D*(amplitude l f (clock T v t)+epsilon l^2))
        (rescale Z t (lam t))) :
    globalPacket e D l a T S f v lam Z :=
  fun _ ht X => ⟨fun h => packet_bound A ht hm (h₀ _ ht h) X,
    fun h => packet_bound A ht hm (h₁ _ ht h) X⟩

end GsqgSingular.MovingProfile
end

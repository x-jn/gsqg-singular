/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.MovingProfileDefect
public import GsqgSingular.MovingProfileCriteria
public import GsqgSingular.MovingProfileNorm
public import GsqgSingular.LateProfileMoving
public import GsqgSingular.LateProfileFamily
public import GsqgSingular.LateProfileShift

@[expose] public section

/-!
# Actual late profiles from a periodic correction

The global derivative estimates can come from two different graphs.
Only the central one contributes to the first-order expansion. The
full physical residual, including both exterior velocities, is used
on the entire time interval.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff Topology
namespace GsqgSingular.MovingProfile

open Scales FrameChain
open TimeChange (freq longitudinal transverse clock)
open StripTimes (epsilon nextScale)
open PacketBudget (radius mass mass_pos)
open GraphLevel (signedDensity scalarPath Admissible Event bands)
open GraphLevel.Estimates (domain rescale Bounded)
open LateProfile (defect Thin)
open LateProfile.Plane (copy Overlap admissible rescaled_bound rate Samples)
open EarlyProfile (affine)
open EarlyKernel (Kd)

variable {α l R e lo hi κ K b first c C τ c₀ C₀ c₁ m D M f a S μ Q r P : ℝ}
  {φ v lam χ β : ℝ → ℝ} {u : ℝ → ℂ}
  {i n : ℕ} {p : Stage b} {θ U Wb : Path} {Z Zb : Event → ℝ}

variable {T' : ℝ}

theorem residual_on_center {O : ℝ → PreparedOld.Input α C₀ l}
    (A : Admissible e (Icc a T') (signedDensity φ) Z)
    (ha : a < T') (hl : ContDiffOn ℝ 1 lam (Icc a T'))
    (hr : fullResidual α l a T' m C₀ C v lam χ β O θ
      (scalarPath (signedDensity φ) lam Z) n) :
    let U := scalarPath (signedDensity φ) lam Z
    lateResidual α l a T' m v χ β (fields α m C₀ C l lam O θ) U (rate a T' U) := by
  intro U t ht z _
  exact LateProfile.Plane.moving_residual A (uniqueDiffOn_Icc ha) hl ht
    (mass_pos m l).le (hr _ ht) z

theorem global_copy (A : Admissible e (Icc a T') (signedDensity φ) Z)
    (Ab : Admissible e (Icc a T') (signedDensity φ) Zb)
    (ho : Overlap e (Icc a T') r P Z Zb) (hr : r < P)
    (hg : graphNorm e D l a T' S f Q v lam Z)
    (hb : graphNorm e D l a T' S f Q v lam Zb) :
    globalPacket e D l a T' S f v lam (copy P Z Zb) := by
  apply global_of_bound (admissible ho hr A Ab) (m := 1) le_rfl
  · exact fun t ht h => rescaled_bound ho hr ht
      ((hg t ht).2.2.2.1 h) ((hb t ht).2.2.2.1 h)
  · exact fun t ht h => rescaled_bound ho hr ht
      ((hg t ht).2.2.2.2 h) ((hb t ht).2.2.2.2 h)

theorem central_copy (Zb : Event → ℝ)
    (hroom : ∀ t ∈ Icc a T', clock T' v t ∈ Icc (-S) 0 →
      |lam t| * (2*radius α 20 l) < P)
    (h : packetLocal α e l a T' S f v lam Z u) :
    packetLocal α e l a T' S f v lam (copy P Z Zb) u := by
  intro t ht hs r₀
  exact LateProfile.Plane.center_jets Zb (fun z => r₀*GraphKernel.firstWave u
    (lam t*z.1,z.2)) (hroom t ht hs) (h t ht hs)

set_option maxHeartbeats 850000 in
theorem after_copy {O : ℝ → PreparedOld.Input α C₀ (L b i)}
    (hp : Band.Bump e φ) (ha : a < T b) (hQ : 0 ≤ Q)
    (hw : Band.SmoothWave e φ (α-1) f μ u) (hj : Band.JetBound e u 1 K)
    (hκ : ∀ x ∈ Band.I e, κ ≤ (u x).re) (hr : r < P)
    (A : Admissible e (Icc a (T b)) (signedDensity φ) Z)
    (Ab : Admissible e (Icc a (T b)) (signedDensity φ) Zb)
    (ho : Overlap e (Icc a (T b)) r P Z Zb) :
    let l := L b i
    let v := p.speed α i
    let lam := TimeChange.freq f (T b) p.F.g
    let S := FirstScale.duration c₀ f (nextScale l)
    let I := Icc a (T b)
    let U := scalarPath (signedDensity φ) lam (copy P Z Zb)
    ContDiffOn ℝ 1 lam I →
    (∀ t ∈ I, clock (T b) v t ∈ Icc (-S) 0 → |lam t| * (2*radius α 20 l) < P) →
    graphNorm e D l a (T b) S f Q v lam Z →
    graphNorm e D l a (T b) S f Q v lam Zb →
    packetLocal α e l a (T b) S f v lam Z u →
    (∀ t ∈ I, Integrable (θ t) ∧
      PreparedYoung.size (θ t) ≤ PreparedYoung.sourceMass c₁ l) →
    fullResidual α l a (T b) m C₀ C v lam (longitudinal p.F) (transverse p.F) O θ U n →
    After α e κ K c₀ C C₀ c₁ m D f a φ i p O θ U := by
  intro l v lam S I U hl hroom hg hb hloc hθ hres
  have hc := admissible ho hr A Ab
  have hs (t : ℝ) (ht : t ∈ I) :=
    LateProfile.Plane.regular_slice (lam := lam) hp A.positive A.narrow A Ab ho hr
      (uniqueDiffOn_Icc ha) ht (hg t ht).1 (hb t ht).1 (hg t ht).2.1 (hb t ht).2.1 hQ
      (hg t ht).2.2.1 (hb t ht).2.2.1
  exact ⟨μ,u,copy P Z Zb,rate a (T b) U,hw,hj,hκ,hc,fun _ _ => rfl,
    global_copy A Ab ho hr hg hb,central_copy Zb hroom hloc,hθ,
    residual_on_center hc ha hl hres,fun t ht => (hs t ht).1,fun t ht => (hs t ht).2⟩

variable {X : Type*} [TopologicalSpace X]

set_option maxHeartbeats 1700000 in
theorem joint_late {a : X → ℝ} {lam : X → ℝ → ℝ} {Z Zb : X → Event → ℝ}
    (h : Band.Bump e φ) (ha : ∀ x, a x ≤ T')
    (A : ∀ x, Admissible e (Icc (a x) T') (signedDensity φ) (Z x))
    (Ab : ∀ x, Admissible e (Icc (a x) T') (signedDensity φ) (Zb x))
    (ho : ∀ x, Overlap e (Icc (a x) T') r P (Z x) (Zb x)) (hr : r < P) :
    let t := fun x : X × Icc (0:ℝ) 1 => a x.1+(T'-a x.1)*x.2
    let L := fun x : X × Icc (0:ℝ) 1 => lam x.1
    Continuous (fun x => L x (t x)) →
    Samples e L t (fun x => Z x.1) → Samples e L t (fun x => Zb x.1) →
    Joint 1 (fun x s => scalarPath (signedDensity φ) (lam x)
      (copy P (Z x) (Zb x)) (a x+(T'-a x)*s)) := by
  intro t L hl hZ hZb
  have ht (x : X × Icc (0:ℝ) 1) : t x ∈ Icc (a x.1) T' := by
    have hp := sub_nonneg.mpr (ha x.1)
    exact ⟨le_add_of_nonneg_right (mul_nonneg hp x.2.property.1),
      (add_le_add le_rfl (mul_le_of_le_one_right hp x.2.property.2)).trans_eq
        (by ring)⟩
  exact LateProfile.Plane.assignment (I := fun x : X × Icc (0:ℝ) 1 => Icc (a x.1) T')
    (lam := L) (s := t) (Z := fun x => Z x.1) (b := fun x => Zb x.1)
    h (fun x => A x.1) (fun x => Ab x.1) (fun x => ho x.1) hr ht hl hZ hZb

end GsqgSingular.MovingProfile
end

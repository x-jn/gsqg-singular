/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.BareGlueDifference
public import GsqgSingular.BareGlueRescale
public import GsqgSingular.BareGlueSize

@[expose] public section

/-!
# Pointwise central agreement for a genuine bare profile
-/

noncomputable section
open Set Real
open scoped ContDiff
namespace GsqgSingular.BareGlue
open MovingFrame
open EarlyEnergy (Cb)
open BareTangent (moving bareEstimate)
open GlobalEnergy (factor)
open OldField (Solenoidal)

variable {T S t w α d a q D : ℝ} {M : ℝ → Mat} {m : ℕ}
variable {F : Frame S M} {f : Field} {U : Velocity} {u : TorusFlow.Regular T U}
variable {P W p : Path} {Ω : Set Point}

set_option maxHeartbeats 800000 in
theorem from_bare (ha : 1 < α) (hb : α < 2) (hw : 0 < w)
    (hsize : size α D d q m) (hT : T ≤ S) (hτ : T ≤ q)
    (hM : ContinuousOn M (Icc 0 T))
    (hu : TorusFlow.Family (fun s : Icc 0 T => U s))
    (hsol : ∀ t ∈ Icc 0 T, Solenoidal (U t))
    (h : bareEstimate (moving F α w d a) u a q m f Ω P)
    (hF : ContinuousOn F.g (Icc 0 T))
    (hχ : ContinuousOn (fun t => chi (M t) (F.e t)) (Icc 0 T))
    (hFp : ∀ t ∈ Icc 0 T, 0 < F.g t)
    (hFd : ∀ t ∈ Ioo 0 T, HasDerivAt F.g (chi (M t) (F.e t) * F.g t) t)
    (hFr : ∀ t ∈ Icc 0 T, ∀ s ∈ Icc t T, F.g t ≤ 2*F.g s)

    (hχH : ∀ t ∈ Icc 0 T, |chi (M t) (F.e t)| ≤ q^4)
    (hχG : ∀ t ∈ Icc 0 T, 2*chi (M t) (F.e t) ≤ q^8)
    (hν : ∀ t ∈ Icc 0 T, |factor α a (F.δ w t)| ≤ q^4)
    (hB : ∀ t ∈ Icc 0 T, (shear (M t) (F.e t))^2 ≤ 2*q^8)
    (hres : ∀ t ∈ Icc 0 T, ∀ x, ‖x‖ ≤ middle D q → ‖F.residual w U t x‖ ≤ 1)
    (hW : Track T 0 W p)
    (hg : ∀ t ∈ Icc 0 T, Cb 40 (W t) q)
    (hzero : ∀ x, ‖x‖ ≤ middle D q → P 0 (F.A w 0 x) = W 0 x)
    (hslow : ∀ t ∈ Icc 0 T, ∀ x, ‖x‖ ≤ middle D q →
       |material α d (factor α a (F.δ w t)) (wind F w U t) (W t) (p t) x|
         ≤ exp (-49500*q^m)) :
    ∀ t ∈ Icc 0 T, JetBound (4*D) 12 ((P t ∘ F.A w t) - W t) (exp (-15000*q^m)) := by
  obtain ⟨hD,hd,hq,hk,h₀,h₁,hR,h₂,h₃,h₄,h₅,h₆⟩ := hsize
  have hq' : 2 ≤ q := (by norm_num : (2:ℝ) ≤ 2^40).trans hq
  have hp : 1 ≤ q := by linarith
  have hg' (t : ℝ) (ht : t ∈ Icc 0 T) : Cb 2 (W t) q :=
    ⟨(hg t ht).reg.of_le (by norm_num),(hg t ht).nonneg,
      fun l hl => (hg t ht).bound l (hl.trans (by decide))⟩

  have hw' (t : ℝ) (ht : t ∈ Icc 0 T) : ContDiff ℝ 1 (wind F w U t) :=
    (wind_smooth F (hsol t ht).smooth w).of_le (by simp)
  have hc (t : ℝ) (ht : t ∈ Icc 0 T) : ContDiff ℝ 2 (pullBare F w P t) :=
    (pullBare_reg hw hT h ht hq).reg.of_le (by norm_num)
  let V := fun s => carrying α d (factor α a (F.δ w s)) (wind F w U s) (pullBare F w P s)
  refine long_central_estimate
    (χ := fun s => chi (M s) (F.e s)) (b := fun s => shear (M s) (F.e s))
    (ν := fun s => factor α a (F.δ w s)) (g := W) (U := V)
    ha hb hd hD h₀ u.positive.le hp hτ (one_le_pow₀ hp) (by positivity)
    (one_le_pow₀ hp) (one_le_pow₀ hp) (zero_le_one.trans hp)
    hR h₂ h₃ h₄ h₅ h₆ hF hχ hFp hFd hFr hχH hχG hν hB
    ((pullBare_track hT hM h).sub hW) hg' ?_ ?_ ?_ ?_ ?_ ?_
  · exact fun t ht => carrying_regular ha hb hd (hw' t ht) (hc t ht) _
  · intro t ht x
    exact (carrying_div ha hb hd (hw' t ht) (hc t ht) _ x).trans
      (wind_div F (hsol t ht) hw (Icc_subset_Icc_right hT ht) x)
  · exact fun t ht x hx => carrying_bound ha hb hd hq' hk (hν t ht)
      (pullBare_reg hw hT h ht hq) (hres t ht x hx)
  · exact fun t ht => difference_reg (pullBare_reg hw hT h ht hq) (hg t ht) hq' _

  · exact fun x hx => sub_eq_zero.mpr (hzero x hx)
  · intro t ht x hx
    have he := material_difference ha hb hd ((hc t ht).of_le (by norm_num))
      ((hg t ht).reg.of_le (by norm_num)) (factor α a (F.δ w t)) (wind F w U t)
      (pullBareRate F w T P t) (p t) x
    exact (le_of_eq (congrArg (fun z : ℝ => q * |z|) he)).trans
      (source_room h₀ h₁ (pullBare_source ha hb hd hw hT hu h ht x) (hslow t ht x hx))

end GsqgSingular.BareGlue


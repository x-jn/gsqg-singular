/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.BareGlueLocalized
public import GsqgSingular.BareGlueStretch

@[expose] public section

/-!
# The central estimate with explicit polynomial costs
-/

noncomputable section
open Set Real MeasureTheory Filter
open scoped Topology ContDiff
namespace GsqgSingular.BareGlue
open EarlyEnergy (Joint area Test Cb)
open EarlyKernel (Kd)
open FourierDeriv (divergence)
open GlobalEnergy (box volume_box)

variable {D d α t S M R A J G V H : ℝ} {n i : ℕ} {f : Field}
  {u p g : Path} {U : Velocity} {χ b ν r : ℝ → ℝ}

def layers (M : ℝ) := ⌈10000*M⌉₊

theorem layers_lower (M : ℝ) : 10000*M ≤ (layers M:ℝ) := Nat.le_ceil _

theorem layers_upper (hM : 0 ≤ M) : (layers M:ℝ) ≤ 10000*M+1 :=
  (Nat.ceil_lt_add_one (by positivity)).le

theorem layers_one (hM : 8 ≤ M) : 1 ≤ layers M := by
  have h : (1:ℝ) ≤ (layers M:ℝ) := by linarith [layers_lower M]
  exact_mod_cast h

theorem central_estimate {F : ℝ → ℝ}
    (ha : 1 < α) (hu : α < 2) (hd : 0 < d) (hD : 1 ≤ D)
    (hM : 8 ≤ M) (hs : 0 ≤ S) (hS : S ≤ 1)
    (hG : 1 ≤ G) (hH : 0 ≤ H) (hV : 1 ≤ V) (hJ : 1 ≤ J) (hA : 0 ≤ A)
    (hR : 11*D*(8*G) ≤ R)
    (hk : 69*(layers M:ℝ)*d ≤ D) (hc : 66*rampCost*layers M*V ≤ D)
    (hvol : (2*R*J)^2 ≤ exp M) (hjet : 2^40*(windowCost*J) ≤ exp M)
    (hprice : gain (price H α A) * S ≤ M)
    (hF : ContinuousOn F (Icc 0 S)) (hχ : ContinuousOn χ (Icc 0 S))
    (hFp : ∀ t ∈ Icc 0 S, 0 < F t)
    (hFd : ∀ t ∈ Ioo 0 S, HasDerivAt F (χ t * F t) t)
    (hFr : ∀ t ∈ Icc 0 S, ∀ u ∈ Icc t S, F t ≤ 2*F u)

    (hχH : ∀ t ∈ Icc 0 S, |χ t| ≤ H) (hχG : ∀ t ∈ Icc 0 S, 2*χ t ≤ G)
    (hν : ∀ t ∈ Icc 0 S, |ν t| ≤ H) (hB : ∀ t ∈ Icc 0 S, (b t)^2 ≤ 2*G)
    (hf : Track S 0 u p)
    (hg : ∀ t ∈ Icc 0 S, Cb 2 (g t) A)
    (hU : ∀ t ∈ Icc 0 S, ContDiff ℝ 1 (U t))
    (hdiv : ∀ t ∈ Icc 0 S, ∀ x, divergence (U t) x = 2*χ t)
    (hv : ∀ t ∈ Icc 0 S, ∀ x, ‖x‖ ≤ R → ‖U t x - drift (χ t) (b t) x‖ ≤ V)
    (hj : ∀ t ∈ Icc 0 S, ContDiff ℝ (40:ℕ) (u t) ∧ JetBound R 40 (u t) J)
    (hz : ∀ x, ‖x‖ ≤ R → u 0 x = 0)
    (he : ∀ t ∈ Icc 0 S, ∀ x, ‖x‖ ≤ R →
      |p t x + advect (U t) (u t) x + ν t * advect (Kd α d (u t)) (g t) x|
        ≤ exp (-49000*M)) :
    ∀ t ∈ Icc 0 S, JetBound (4*D) 12 (u t) (exp (-15000*M)) := by
  let n := layers M
  let R₀ := breadth S G F
  let E := localized D n R₀ u
  have hD' := zero_lt_one.trans_le hD
  have hn : 1 ≤ n := layers_one hM
  have h₁ : ∀ t ∈ Icc 0 S, 1 ≤ R₀ t := fun _ ht =>
    breadth_lower hF hFp hFd hχG ht

  have h₂ : ∀ t ∈ Icc 0 S, R₀ t ≤ 8*G := fun _ ht =>
    breadth_upper hF hFp hFr hS hG ht
  have h₃ (i : ℕ) := localized_time hD' hn (breadth_cont hF hFp hs G)
    (breadthRate_cont hF hFp hs hχ G) (fun t ht => breadth_deriv hF hFp ht (hFd t ht) G)
    h₁ h₂ hf i
  have hbase (t : ℝ) (ht : t ∈ Icc 0 S) : E 0 t ≤ exp M :=
    (mask_error hD' hn ht.1 (h₁ t ht) (h₂ t ht) hR (hj t ht).1.continuous
      (fun x hx => (hj t ht).2 [] (Nat.zero_le _) x hx) 0).trans hvol
  have hinit (i : ℕ) (_ : i < n) : E (i+1) 0 ≤ 0 :=
    (localized_zero hD' hn (h₁ 0 (left_mem_Icc.mpr hs)) (h₂ 0 (left_mem_Icc.mpr hs))
      hR hz (i+1)).le
  have hR' : 5*D ≤ R := by
    linarith only [hD',hR,mul_le_mul_of_nonneg_left hG hD'.le]
  have hvol' := area_room (show 0 ≤ R by linarith) hJ hvol
  have hc' (i : ℕ) (_ : i < n) : ContinuousOn (E (i+1)) (Icc 0 S) := (h₃ (i+1)).1
  have hd' (i : ℕ) (_ : i < n) (t : ℝ) (ht : t ∈ Ioo 0 S) :
      ∃ z, HasDerivAt (E (i+1)) z t ∧ z ≤ price H α A * E i t + exp (-90000*M) := by
    have ht' := Ioo_subset_Icc_self ht
    exact ⟨_,(h₃ (i+1)).2 t ht, localized_flux (u := u) (p := p) (M := M)
      (r := R₀) (χ := χ) (ν := ν) (b := b) (U := U) (g := g) ha hu hd hD' hn (by linarith)
      (Icc_subset_Icc_right hS ht') (h₁ t ht') (h₂ t ht') hR hvol' hk hV hc

      (hχH t ht') (hν t ht') (hB t ht') ((hj t ht').1.of_le (by norm_num))
      (hf.rate ht').continuous (hg t ht') (hU t ht') (hdiv t ht') (hv t ht') (he t ht') i⟩
  intro t ht
  have hlast : E n t ≤ exp (-80000*M) :=
    ladder (price_nonneg ha hH hA) (by linarith) (layers_lower M) (layers_upper (by linarith))
      hprice hbase hinit hc' hd' ht
  have htest : Test (layerMask D n R₀ n t) :=
    ⟨(mask_smooth D n n t (R₀ t)).continuous,EarlyEnergy.slab_compact (mask_slab hD' hn h₁ h₂ n) ht⟩
  exact local_interpolation hD hM (hj t ht).1 (zero_le_one.trans hJ)
    ((hj t ht).2.lower le_rfl hR') hjet htest hlast (fun _ hx =>
      mask_inside hD' hn le_rfl (Icc_subset_Icc_right hS ht) (h₁ t ht) hx)

end GsqgSingular.BareGlue

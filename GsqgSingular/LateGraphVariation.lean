/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.LateGraphSlice
public import GsqgSingular.Horizontal.Scale

@[expose] public section

/-!
# Changing the reference frequency on a bounded part of the path

Only the instantaneous upper and lower bounds enter this estimate.
-/

noncomputable section
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 750000
open Set Real
namespace GsqgSingular.LateGraph.Moving.Stretch
open Horizontal Horizontal.VerticalJet Horizontal.Capped

variable {P : Moving} {ε α Q M R η ω : ℝ} {m : ℕ} {φ : ℝ → ℝ}
  (S T : Stretch P) (D : KernelData ε m)

def ordinary (M : ℝ) := M^m * (D.cost * 2^m * 8) * M^m

def variation (M : ℝ) := M^m * D.full.scaleCost 0 1 1 * M^m

theorem ordinary_nonneg (hM : 0 ≤ M) : 0 ≤ ordinary D M := by
  have := D.cost_nonneg
  unfold ordinary
  positivity

theorem variation_nonneg (hM : 0 ≤ M) : 0 ≤ variation D M := by
  have := D.full.scaleCost_nonneg le_rfl zero_le_one 1
  unfold variation
  positivity

theorem local_transfer (hM : 1 ≤ M) (hω : 0 ≤ ω) (hu : ω ≤ M) (hv : 1 ≤ M*ω)
    (k : ℝ) (u v : Jet (domain ε) m) (hR : 0 ≤ R)
    (h : A ω k v ≤ R * A ω k u) :
    A 1 k v ≤ (M^m * R * M^m) * A 1 k u := by
  have h₁ := A_compare hM zero_le_one hω hv k v
  have h₂ := A_compare hM hω zero_le_one (by rwa [mul_one]) k u
  have h₃ := h.trans (mul_le_mul_of_nonneg_left h₂ hR)
  exact h₁.trans ((mul_le_mul_of_nonneg_left h₃
    (pow_nonneg (zero_le_one.trans hM) _)).trans_eq (by ring))

theorem local_one (k : ℝ) (u : Path P ε m) (t : P.Time) (hM : 1 ≤ M)
    (h₁ : S.lam t ≤ M) (h₂ : 1 ≤ M*S.lam t) :
    A 1 k ((S.kernel D).atMode k u t) ≤ ordinary D M * A 1 k (u t) := by
  rw [S.kernel_eq]
  have := D.cost_nonneg
  apply local_transfer hM (S.pos t).le h₁ h₂ k _ _ (by positivity)
  have h := D.kernel_bound S.weights (fun _ : Fin 1 => k) (fun _ => u) t
  simpa only [Fin.sum_univ_one, Fin.prod_univ_one,Fintype.card_fin,Nat.cast_one,
    one_add_one_eq_two,pow_one] using! h

theorem local_change (k : ℝ) (u : Path P ε m) (t : P.Time) (hM : 1 ≤ M)
    (h₁ : S.lam t ≤ M) (h₂ : 1 ≤ M*S.lam t)
    (hr : T.lam t / S.lam t ∈ Icc (1/2:ℝ) 2)
    (hη : 0 ≤ η) (hd : |T.lam t - S.lam t| ≤ η * S.lam t) :
    A 1 k ((S.kernel D.full).atMode k u t - (T.kernel D.full).atMode k u t) ≤
      variation D M * η * A 1 k (u t) := by
  rw [S.kernel_eq,T.kernel_eq]
  have h := D.full.scale_kernel S.weights T.weights GraphKernel.LogCutoff.full t
    hr hd (fun _ : Fin 1 => k) (fun _ => u)
  simp only [Fin.sum_univ_one, Fin.prod_univ_one,Fintype.card_fin] at h
  refine (local_transfer hM (S.pos t).le h₁ h₂ k _ _
    (D.full.scaleCost_nonneg le_rfl hη 1) h).trans_eq ?_
  rw [variation,KernelData.scaleCost,KernelData.scaleCost]
  ring

theorem A_minus {E : Set ℝ} [CompactSpace E] (k : ℝ) (u v : Jet E m) :
    A 1 k (u-v) ≤ A 1 k u + A 1 k v := by
  rw [sub_eq_add_neg,← neg_one_smul ℂ]
  refine (A_add zero_le_one _ _ _).trans_eq ?_
  rw [A_smul,norm_neg,norm_one,one_mul]

def ratio : C(P.Time,ℂ) :=
  ⟨fun t => ((T.lam t / S.lam t : ℝ):ℂ),
    Complex.continuous_ofReal.comp (T.lam.continuous.div S.lam.continuous
      (fun t => (S.pos t).ne'))⟩

theorem ratio_norm (t : P.Time) (h : |T.lam t - S.lam t| ≤ η * S.lam t) :
    ‖S.ratio T t - 1‖ ≤ η := by
  change ‖((T.lam t / S.lam t : ℝ):ℂ) - 1‖ ≤ η
  rw [← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
    div_sub_one (S.pos t).ne',abs_div,abs_of_pos (S.pos t),div_le_iff₀ (S.pos t)]
  exact h

theorem ratios (k : ℝ) (u : Path P ε m) (t : P.Time) (hM : 1 ≤ M)
    (h₁ : S.lam t ≤ M) (h₂ : 1 ≤ M*S.lam t)
    (h₃ : T.lam t ≤ M) (h₄ : 1 ≤ M*T.lam t)
    (hr : T.lam t / S.lam t ∈ Icc (1/2:ℝ) 2)
    (hη : 0 ≤ η) (hd : |T.lam t - S.lam t| ≤ η * S.lam t) :
    A 1 k ((S.kernel D.full).atMode k u t - S.ratio T t • (T.kernel D.full).atMode k u t) ≤
      (variation D M + ordinary D.full M) * η * A 1 k (u t) := by
  let v := (T.kernel D.full).atMode k u t
  let z := (S.kernel D.full).atMode k u t
  change A 1 k (z - S.ratio T t • v) ≤ _
  rw [show z - S.ratio T t • v = z-v - (S.ratio T t-1) • v by
    rw [sub_smul,one_smul,sub_sub_sub_cancel_right]]
  refine (A_minus _ _ _).trans ?_
  rw [A_smul]
  have h := S.local_change T D k u t hM h₁ h₂ hr hη hd
  have h' := mul_le_mul (S.ratio_norm T t hd) (T.local_one D.full k u t hM h₃ h₄)
    (A_nonneg zero_le_one ..) hη
  exact (add_le_add h h').trans_eq (by ring)

end GsqgSingular.LateGraph.Moving.Stretch

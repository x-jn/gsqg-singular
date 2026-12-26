/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.BareTangentResult
public import GsqgSingular.BareTangentFrame
public import GsqgSingular.OldFieldProbe

@[expose] public section

/-!
# A uniform bare profile on every prefix of every moving row

The full time and the amplitude come from the cascade. The single
large-scale threshold is fixed before the row, the prefix, the external
velocity, and the frame are chosen.
-/

noncomputable section
open Set Filter Real
namespace GsqgSingular.BareTangent
open TorusFlow Scales
open OldFlow (CommonGrowth)
open MovingFrame (Mat Frame)
open PV.Convolution.Growth (Gevrey)
open Band (Bump)

variable {α e : ℝ} {φ : ℝ → ℝ} {m : ℕ}

theorem eventually_size (ha : 1 < α) (hb : α < 2) :
    ∀ᶠ b : ℝ in atTop, ∀ i : ℕ,
      let q := Q b (i+1)
      let r := exp (α/100 * √(L b i)) * q^1000
      4 ≤ q ∧ 2 ≤ r ∧ w b i*r ≤ 1 ∧ T b ≤ q := by
  filter_upwards [eventually_ge_atTop 40,OldField.eventually_Q 4,
    OldField.eventually_budget ha hb] with b h₁ h₂ h₃
  intro i q r
  have hb' : 0 < b := by linarith
  have hq : 4 ≤ q := h₂ (i+1)
  have hq' : 1 ≤ q := by linarith
  have hr : 2 ≤ r := by
    have hα := zero_lt_one.trans ha
    have h : 1 ≤ exp (α/100 * √(L b i)) := one_le_exp (by positivity)
    exact (show 2 ≤ q by linarith).trans ((le_self_pow₀ hq' (by decide : (1000:ℕ) ≠ 0)).trans
      (le_mul_of_one_le_left (by positivity) h))
  refine ⟨hq,hr,?_,?_⟩
  · have h₄ := (h₃ i).2.2.2.1
    have hw : w b i ≤ exp (-(9/10)*L b i^(9/10:ℝ)) := by
      rw [w,exp_le_exp]
      linarith only [show 0 ≤ L b i^(9/10:ℝ) by have := L_pos b i; positivity]
    have h₅ := mul_le_mul_of_nonneg_right hw (by linarith : 0 ≤ r)
    unfold r q at h₅ ⊢
    linarith only [h₄,h₅]
  · have hl := log_L_ge_base hb' (i+1)
    rw [← log_le_log_iff (T_pos _) (Q_pos _ _),T,log_pow,L_zero,log_exp,log_Q]
    push_cast
    nlinarith only [h₁,hl]

/-- Common growth, the tube tests and the scaled jets are the only
quantitative flow inputs. In particular no direction body or norm
bound on any positive-time profile is given as input. -/
theorem eventually_bare (ha : 1 < α) (hb : α < 2)
    (hφ : Bump e φ) (he : e ≤ 1/10) (hgev : Gevrey univ φ) (hm : 1 ≤ m) :
    ∀ᶠ b : ℝ in atTop, ∀ i : ℕ,
      let l := L b i
      let q := Q b (i+1)
      let D := exp (α/100 * √l)
      let r := D*q^1000
      let d := D^(1-(α-1)/20)
      let h := exp (l^(1/3:ℝ))
      let ρ := exp (-(α/200)*√l)
      let n := ⌈q^m⌉₊
      let f := seed φ (w b i) r
      let S := copies (Metric.closedBall 0 (w b i*r))
      ∀ {M : ℝ → Mat} (F : Frame (T b) M) {t : ℝ} (_ : t ≤ T b)
        {U : Velocity} (u : Regular t U) {A : ℝ → Set Mat},
        Family (fun s : Icc 0 t => U s) →
        (∀ s ∈ Icc 0 t, ∀ x, U s (-x) = -U s x) →
        (∀ s ∈ Icc 0 t, F.g s ≤ 2 * F.g (T b)) →
        CommonGrowth A F.g 0 t (q^5) →
        Chords u S A F.g (w b i) h (4*(q^6)^2*ρ) →
        (∀ s ∈ Icc 0 t, ∀ z ∈ transported u S s,
          ScaledJets (U s) z (F.δ (w b i) s) (q^6) ρ (41+n)) →
        let a := H b (i+1) * (F.δ (w b i) (T b))^α
        let K := moving F α (w b i) d a
        bareEstimate K u a q m f S (profile K u f n) := by
  obtain ⟨C,hC,hcore⟩ := core_weight hφ he hgev
  obtain ⟨B,hB,hext⟩ := exterior_estimate ha hb
  filter_upwards [eventually_size ha hb,OldField.eventually_probe ha hb m,
    OldField.eventually_Q C,OldField.eventually_Q B,
    OldField.eventually_Q (((41:ℕ).factorial:ℝ)^4*4),eventually_growth ha hb m]
      with b hsize hprobe hC' hB' hconv hgrowth
  intro i l q D r d h ρ n f S M F t ht U u A hu ho hg hG hc hj a K
  obtain ⟨hq,hr,hs,hT⟩ := hsize i
  obtain ⟨hh,hdh,hR,hΩ,ε,η,hε,hε',hη,hη₀,hsmall⟩ := hprobe i
  obtain ⟨hε₀,hη'⟩ := hsmall t u.positive (ht.trans hT)
  have hw := w_pos b i
  have hd : 0 < d := (zero_lt_one.trans_le hh).trans_le hdh
  have hK : K.Valid t := moving_valid F ha hb hw hd ht _
  have hN : ∀ s ∈ Icc 0 t, |K.ν s| ≤ q^4 :=
    moving_magnitude F ha hb hw d ht (H_pos b (i+1)).le hq (H_le_Q_cube b (i+1)) hg
  have hmask (s) (hst : s ∈ Icc 0 t) : K.δ s*h ≤ K.r s :=
    mul_le_mul_of_nonneg_left hdh (hK.2.2.1 _ hst).le
  exact bare hK u hu ho hφ he hgev hG
    (fun _ h₁ => F.positive _ (Icc_subset_Icc_right ht h₁)) F.g_zero
    (fun _ _ => rfl) (fun _ _ => rfl) hN hmask hw hr hs hh hR
    (le_trans (by norm_num : (2:ℝ) ≤ 4) hq) hm rfl (ht.trans hT) (exp_pos _).le
    hΩ hc hj hε hε' hε₀ hη hη' hη₀ hB (hB' (i+1)) hext hC (hC' (i+1))
    hcore (hconv (i+1)) (hgrowth i)

end GsqgSingular.BareTangent

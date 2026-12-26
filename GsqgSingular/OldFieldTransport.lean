/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.OldFieldEarly
public import GsqgSingular.OldFieldShear
public import GsqgSingular.EarlyEnergyTime

@[expose] public section

/-!
# Transferring the slow graph and early energy estimates

This route only uses the first spatial derivative of the slow profile.
It is compatible with closeness estimates on every cell and does not
require an additional weighted estimate for the physical scalar.
-/

noncomputable section
open Set Filter
open scoped ContDiff
namespace GsqgSingular.OldField
open GraphLevel StripTimes PacketBudget
open EarlyProfile (Spatial CompactSlab Margins)
open EarlyEnergy (slab_compact sobolev)

variable {e B c l : ℝ} {φ : ℝ → ℝ} {F G P : Field}

theorem add_first {J K : ℝ} (h : ContDiff ℝ 1 F)
    (hF : ∀ x, ‖fderiv ℝ F x‖ ≤ J)
    (h' : ContDiff ℝ 1 (G-F)) (hE : ∀ x, ‖fderiv ℝ (G-F) x‖ ≤ K) :
    ContDiff ℝ 1 G ∧ ∀ x, ‖fderiv ℝ G x‖ ≤ K+J := by
  have hg : ContDiff ℝ 1 G := by simpa only [Pi.sub_apply,sub_add_cancel] using h'.add h
  refine ⟨hg,?_⟩
  intro x
  have hd := hE x
  rw [fderiv_sub (hg.differentiable one_ne_zero x) (h.differentiable one_ne_zero x)] at hd
  linarith only [hF x,hd,norm_sub_norm_le (fderiv ℝ G x) (fderiv ℝ F x)]

theorem strip_first (hp : Band.Bump e φ) (hB : 0 ≤ B)
    (hb : ∀ y, |signedDensity φ y| ≤ B) (x : Point) : ‖fderiv ℝ (strip φ) x‖ ≤ B := by
  apply ContinuousLinearMap.opNorm_le_bound _ hB
  intro v
  rw [strip_derivative hp,Real.norm_eq_abs,abs_mul,abs_neg]
  exact mul_le_mul (hb _) (norm_snd_le v) (abs_nonneg _) hB

theorem transfer_first (hp : Band.Bump e φ) (hB : 0 ≤ B)
    (hb : ∀ y, |signedDensity φ y| ≤ B) {n : ℕ} (hn : 1 ≤ n)
    (hF : ContDiff ℝ n (F-strip φ))
    (hF' : ∀ k ≤ n, ∀ z, ‖iteratedFDeriv ℝ k (F-strip φ) z‖ ≤ epsilon l^2)
    (hP : ContDiff ℝ 3 (P-F)) (hs : HasCompactSupport (P-F))
    (hE : sobolev 3 (P-F) ≤ epsilon l^2) :
    ContDiff ℝ 1 P ∧ (∀ z, ‖fderiv ℝ P z‖ ≤ 4*epsilon l^2+(epsilon l^2+B)) ∧
    (∀ z, |P z-strip φ z| ≤ 3*epsilon l^2) := by
  have hg : ContDiff ℝ 1 (strip φ) := (hp.b_smooth.comp contDiff_snd).of_le (by simp)
  have h₁ : ContDiff ℝ 1 (F-strip φ) := hF.of_le (by exact_mod_cast hn)
  have h₂ (z : Point) : ‖fderiv ℝ (F-strip φ) z‖ ≤ epsilon l^2 := by
    rw [← norm_iteratedFDeriv_one]
    exact hF' 1 hn z
  obtain ⟨hf,hf'⟩ := add_first hg (strip_first hp hB hb) h₁ h₂
  have h₃ : ContDiff ℝ 1 (P-F) := hP.of_le (by norm_num)
  have h₄ (z : Point) : ‖fderiv ℝ (P-F) z‖ ≤ 4*epsilon l^2 :=
    (sobolev_first hP hs z).2.trans (mul_le_mul_of_nonneg_left hE (by norm_num))
  obtain ⟨hr,hr'⟩ := add_first hf hf' h₃ h₄
  refine ⟨hr,hr',?_⟩
  intro z
  have hd := hF' 0 (Nat.zero_le _) z
  rw [norm_iteratedFDeriv_zero,Real.norm_eq_abs,Pi.sub_apply] at hd
  have he : |P z-F z| ≤ 2*epsilon l^2 :=
    (sobolev_first hP hs z).1.trans (mul_le_mul_of_nonneg_left hE zero_le_two)
  exact (abs_sub_le _ _ _).trans ((add_le_add he hd).trans_eq (by ring))

/-- The four inputs after the order requirements match the slow
closeness, early regularity, margins and third-order energy bound. -/
theorem transport_first (hp : Band.Bump e φ) (hB : 0 ≤ B)
    (hb : ∀ y, |signedDensity φ y| ≤ B) (hc : 0 < c) (α : ℝ) :
    ∀ᶠ l : ℝ in atTop, ∀ {a : ℝ} {W₀ F : Path} {m n : ℕ},
      3 ≤ m → 1 ≤ n →
      (∀ t : Icc 0 a, let v := F t-strip φ;
        ContDiff ℝ n v ∧ ∀ k ≤ n, ∀ z, ‖iteratedFDeriv ℝ k v z‖ ≤ epsilon l^2) →
      Spatial a m (W₀-F) → CompactSlab a (W₀-F) →
      (∀ t ∈ Icc 0 a, Margins (W₀ t)) →
      (∀ t ∈ Icc 0 a, sobolev 3 ((W₀-F) t) ≤ forcing c l) →
      ∀ t ∈ Icc 0 a, Margins (W₀ t) ∧ ContDiff ℝ 1 (W₀ t) ∧
        (∀ z, ‖fderiv ℝ (W₀ t) z‖ ≤ 5+B) ∧
        ∀ z : Point, |z.1| ≤ radius α 20 l → |W₀ t z-strip φ z| ≤ 3*epsilon l^2 := by
  filter_upwards [forcing_le hc,eventually_gt_atTop 0] with l he hl
  intro a W₀ F m n hm hn hF hr hs hM hE t ht
  obtain ⟨hf,hf'⟩ := hF ⟨t,ht⟩
  have hp' : ContDiff ℝ 3 (W₀ t-F t) := (hr.1 t ht).of_le (by exact_mod_cast hm)
  obtain ⟨hg,hg',hv⟩ := transfer_first hp hB hb hn hf hf' hp' (slab_compact hs ht)
    ((hE _ ht).trans he)
  have hε : epsilon l ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Real.rpow_nonneg
    (Real.rpow_nonneg hl.le _) _))
  exact ⟨hM t ht,hg,fun z => (hg' z).trans (by
    linarith only [pow_le_one₀ (epsilon_pos l).le hε (n := 2)]),fun z _ => hv z⟩

end GsqgSingular.OldField
end

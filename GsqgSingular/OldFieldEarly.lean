/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.OldFieldBridge
public import GsqgSingular.OldFieldSobolev

@[expose] public section

/-!
# Spatial bounds on the early physical profile

Only three ordinary Sobolev derivatives of the compactly supported
difference enter. The background is treated at its own frequency.
-/

noncomputable section
open Set Real Filter
namespace GsqgSingular.OldField
open GraphLevel StripTimes PacketBudget
open EarlyEnergy (Caps jet_sup sobolev size sumArea weightedArea wt factor)
open GlobalEnergy (axis jet)

variable {e t B J c l : ℝ} {φ lam : ℝ → ℝ}
    {I : Set ℝ} {Z : Event → ℝ} {P F : Field}

theorem sobolev_first (hp : ContDiff ℝ 3 P) (hs : HasCompactSupport P) (z : Point) :
    |P z| ≤ 2 * sobolev 3 P ∧ ‖fderiv ℝ P z‖ ≤ 4 * sobolev 3 P := by
  have hc : Caps 3 1 1 1 := by
    refine ⟨zero_lt_one,fun _ _ => ?_,fun _ _ => ?_⟩ <;> simp [wt,factor]
  have h (w : List Bool) (hw : w.length ≤ 1) : |jet 1 w P z| ≤ 2*sobolev 3 P := by
    have hj := jet_sup (n := 3) (w := w) hc hp hs le_rfl
      (show Continuous (1 : Field) from continuous_const) (fun _ => le_rfl)
      (show w.length+2 ≤ 3 by omega) z
    simpa [size,sumArea,weightedArea,wt,factor,sobolev] using hj
  have hi (i : Bool) : ‖fderiv ℝ P z (axis i)‖ ≤ 2*sobolev 3 P := by
    simpa only [jet,GlobalEnergy.step,one_smul,Real.norm_eq_abs] using h [i] le_rfl
  have h₀ : 0 ≤ sobolev 3 P := Real.sqrt_nonneg _
  refine ⟨h [] (by decide),ContinuousLinearMap.opNorm_le_bound _ (by positivity) ?_⟩
  intro v
  have hv : v.1 • axis false + v.2 • axis true = v := by
    ext <;> simp [axis]
  calc
    ‖fderiv ℝ P z v‖ =
        ‖v.1 • fderiv ℝ P z (axis false) + v.2 • fderiv ℝ P z (axis true)‖ := by
      rw [← map_smul,← map_smul,← map_add,hv]
    _ ≤ ‖v.1 • fderiv ℝ P z (axis false)‖ + ‖v.2 • fderiv ℝ P z (axis true)‖ :=
      norm_add_le _ _
    _ ≤ ‖v‖*(2*sobolev 3 P) + ‖v‖*(2*sobolev 3 P) := by
      rw [norm_smul,norm_smul]
      exact add_le_add (mul_le_mul (norm_fst_le v) (hi false) (norm_nonneg _) (norm_nonneg _))
        (mul_le_mul (norm_snd_le v) (hi true) (norm_nonneg _) (norm_nonneg _))
    _ = 4 * sobolev 3 P * ‖v‖ := by ring

theorem early_profile (hp : Band.Bump e φ) (h : Admissible e I (signedDensity φ) Z)
    (hi : UniqueDiffOn ℝ I) (ht : t ∈ I)
    (hB : 0 ≤ B) (hb : ∀ y, |signedDensity φ y| ≤ B)
    (hJ : ∃ M, 0 ≤ M ∧ HorizontalBound I e Z t M ∧ |lam t| * M ≤ J)
    (hZ : ∀ x, ∀ y ∈ bands e, |Z ((t,x),y)| ≤ epsilon l^2)
    (hF : F = slice (GraphLevel.W (signedDensity φ) lam Z) t)
    (hc : ContDiff ℝ 3 (P-F)) (hs : HasCompactSupport (P-F))
    (hS : sobolev 3 (P-F) ≤ epsilon l^2) (hl : 0 < l) :
    ContDiff ℝ 1 P ∧ (∀ z, ‖fderiv ℝ P z‖ ≤ 4+(1+J)*(2*B)) ∧
    (∀ z, |P z-strip φ z| ≤ (2+2*B)*epsilon l^2) := by
  obtain ⟨h₁,h₂⟩ := branch_smooth h hi ht hB hb hJ
  rw [← hF] at h₁ h₂
  have h₃ : ContDiff ℝ 1 (P-F) := hc.of_le (by norm_num)
  have hp' : ContDiff ℝ 1 P := by simpa only [Pi.sub_apply,sub_add_cancel] using h₃.add h₁
  have hε : epsilon l ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr (Real.rpow_nonneg
    (Real.rpow_nonneg hl.le _) _))
  have hS' : sobolev 3 (P-F) ≤ 1 :=
    hS.trans (pow_le_one₀ (epsilon_pos l).le hε)
  refine ⟨hp',?_,?_⟩
  · intro z
    have hg := (sobolev_first hc hs z).2
    rw [fderiv_sub (hp'.differentiable one_ne_zero z) (h₁.differentiable one_ne_zero z)] at hg
    linarith only [hg,hS',h₂ z,norm_sub_norm_le (fderiv ℝ P z) (fderiv ℝ F z)]
  intro z
  have hh : |F z-strip φ z| ≤ 2*B*epsilon l^2 := by
    rw [hF]
    exact graph_small hp h ht hB (sq_nonneg _) hb hZ lam z
  have he : |P z-F z| ≤ 2*epsilon l^2 :=
    (sobolev_first hc hs z).1.trans (mul_le_mul_of_nonneg_left hS zero_le_two)
  exact (abs_sub_le _ _ _).trans ((add_le_add he hh).trans_eq (by ring))

theorem forcing_le (hc : 0 < c) :
    ∀ᶠ l : ℝ in atTop, forcing c l ≤ epsilon l^2 := by
  filter_upwards [eventually_gt_atTop 0,
    edge_bounds (by positivity : 0 < c/4) (by linarith : c/4 < c/2)] with l hl h
  obtain ⟨he,hs,hs',_,_,hc'⟩ := h
  have hε := epsilon_pos l
  have hε' : epsilon l ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr (Real.rpow_nonneg
    (Real.rpow_nonneg hl.le _) _))
  exact hc'.trans ((mul_le_of_le_one_right (by positivity) hs').trans
    ((mul_le_of_le_one_right (by positivity) (hs.trans hs')).trans
      (pow_le_pow_of_le_one hε.le hε' (by decide))))

theorem early_energy (hp : Band.Bump e φ) (hB : 0 ≤ B)
    (hb : ∀ y, |signedDensity φ y| ≤ B) (hc : 0 < c) (α J : ℝ) :
    ∀ᶠ l : ℝ in atTop, ∀ {a : ℝ} {W₀ F : Path} {lam : ℝ → ℝ} {Z : Event → ℝ},
      let I := Icc 0 a
      Admissible e I (signedDensity φ) Z → 0 < a →
      (∀ t ∈ I, ∃ N, 0 ≤ N ∧ HorizontalBound I e Z t N ∧ |lam t| * N ≤ J) →
      (∀ t ∈ I, ∀ x, ∀ y ∈ bands e, |Z ((t,x),y)| ≤ epsilon l^2) →
      EqOn F (slice (GraphLevel.W (signedDensity φ) lam Z)) I →
      (∀ t ∈ I, EarlyProfile.Margins (W₀ t) ∧ ContDiff ℝ 3 (W₀ t-F t) ∧
        HasCompactSupport (W₀ t-F t) ∧ sobolev 3 (W₀ t-F t) ≤ forcing c l) →
      ∀ t ∈ I, EarlyProfile.Margins (W₀ t) ∧ ContDiff ℝ 1 (W₀ t) ∧
        (∀ z, ‖fderiv ℝ (W₀ t) z‖ ≤ 4+(1+J)*(2*B)) ∧
        ∀ z : Point, |z.1| ≤ radius α 20 l → |W₀ t z-strip φ z| ≤ (2+2*B)*epsilon l^2 := by
  filter_upwards [eventually_gt_atTop 0,forcing_le hc] with l hl he
  intro a W₀ F lam Z I hZ ha hj hz hf h t ht
  obtain ⟨hm,hr,hs,hS⟩ := h t ht
  obtain ⟨hP,h₁,h₂⟩ := early_profile hp hZ (uniqueDiffOn_Icc ha) ht hB hb
    (hj _ ht) (hz _ ht) (hf ht) hr hs (hS.trans he) hl
  exact ⟨hm,hP,h₁,fun z _ => h₂ z⟩

end GsqgSingular.OldField
end

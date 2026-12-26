/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.LateProfileInitial
public import GsqgSingular.EarlyEnergyBox
public import GsqgSingular.PacketBudgetEarly

@[expose] public section

/-!
# Localized terminal datum for backward transport

The comparison uses only m+1 derivatives of the slow graph. On the
late side the only high-order input is the differentiated initial
packet. Support, the two plateaux and a uniform first-order bound are
obtained for the actual scalar, prior to solving the early equation.
-/

noncomputable section
open Set Filter
open scoped ContDiff NNReal
namespace GsqgSingular.LateProfile.Initial
open GraphLevel GraphLevel.Estimates Real StripTimes

theorem profile_sup {m : ℕ} {g : Field} {G : ℝ} (h : ContDiff ℝ (m+1:ℕ) g)
    (hr : ∀ x, g x ∈ Icc (0:ℝ) 1) (hd : ∀ x, ‖fderiv ℝ g x‖ ≤ G) :
    GlobalEnergy.SupBound 1 1 g (max 1 G) := by
  have hh : ContDiff ℝ (1:ℕ) g := h.of_le (by exact_mod_cast (show 1 ≤ m+1 by omega))
  refine of_spatial hh ?_
  intro k hk x
  rcases (show k = 0 ∨ k = 1 by omega) with rfl|rfl
  · rw [norm_iteratedFDeriv_zero,Real.norm_eq_abs,abs_of_nonneg (hr x).1]
    exact (hr x).2.trans (le_max_left _ _)
  · rw [norm_iteratedFDeriv_one]
    exact (hd x).trans (le_max_right _ _)

variable {e B c : ℝ} {φ : ℝ → ℝ}

theorem from_gap (h : Band.Bump e φ) (he : 0 < e) (he' : e ≤ 1/10)
    (hB : 0 ≤ B) (hc : 0 < c) (A : ℝ) (m : ℕ) :
    ∃ G : ℝ≥0, ∀ᶠ l : ℝ in atTop,
    ∀ {I : Set ℝ} {Z b : Event → ℝ} {lam : ℝ → ℝ} {t P r L R re : ℝ},
      Admissible e I (signedDensity φ) Z → Admissible e I (signedDensity φ) b →
      Plane.Overlap e I r P Z b → r < P → UniqueDiffOn ℝ I → t ∈ I →
      0 < L → L ≤ lam t → r < L * R → 0 ≤ R →
      Thin e Z t → Thin e b t →
      (∀ x, ∀ y ∈ bands e, Z ((t,-x),-y) = -Z ((t,x),y)) →
      (∀ x, ∀ y ∈ bands e, b ((t,-x),-y) = -b ((t,x),y)) →
      Bounded (domain e) (m+1) B (rescale b t (lam t)) →
      0 ≤ re → re ≤ exp (-c*nextScale l) →
      Bounded (domain e) (m+1) (q l ^ A * re) (rescale Z t (lam t) - rescale b t (lam t)) →
      let g := scalarPath (signedDensity φ) lam (Plane.copy P Z b) t
      let g₀ := scalarPath (signedDensity φ) lam b t
      ContDiff ℝ (m+1:ℕ) g ∧ (∀ x, ‖fderiv ℝ g x‖ ≤ G) ∧
      GlobalEnergy.SupBound 1 1 g G ∧ (∀ x, g x ∈ Icc (0:ℝ) 1) ∧ Function.Even g ∧
      (∀ x, |x.2| ≤ 86/100 → g x = 1) ∧ (∀ x, 114/100 ≤ |x.2| → g x = 0) ∧
      g 0 = 1 ∧ (∀ x, R < |x.1| → g x = g₀ x) ∧
      EarlyEnergy.Localized m R (q l ^ (1+A) * re) (g-g₀) := by
  obtain ⟨C,G,_,_,hjoin⟩ := Plane.join h he he' m (show 0 ≤ 1+B by positivity)
  refine ⟨⟨max 1 G,zero_le_one.trans (le_max_left _ _)⟩,?_⟩
  filter_upwards [PacketBudget.precursor_cost hc zero_lt_one A 0,
    tendsto_q.eventually_ge_atTop C] with l hl hC
  rw [zero_mul,Real.exp_zero,mul_one] at hl
  intro I Z b lam t P r L R re H Hb ho hr hi ht hL hfreq hR hR₀ hz hb hz' hb' hbg
    hre hre' hgap g g₀
  have hq := Real.rpow_pos_of_pos (q_pos l) A
  have hd := mul_nonneg hq.le hre
  have hd' := (mul_le_mul_of_nonneg_left hre' hq.le).trans hl
  have hu : UniqueDiffOn ℝ (domain e) := uniqueDiffOn_univ.prod (unique_bands he)
  have hZ : Bounded (domain e) (m+1) (1+B) (rescale Z t (lam t)) := by
    have hsum := Primitive.add_bound hu (hgap.enlarge hd') hbg
    rwa [sub_add_cancel] at hsum
  obtain ⟨hg,hg',hv,hodd,hh,hext,hag,hs,hs',_,_,hsup⟩ :=
    hjoin (lam := lam) H Hb ho hr hi ht hL hfreq hR hz hb hz' hb' hZ
      (hbg.enlarge (le_add_of_nonneg_left zero_le_one)) hd (hgap.truncate (Nat.le_succ _))
  have heq : C * (q l ^ A * re) ≤ q l ^ (1+A) * re := by
    rw [Real.rpow_add (q_pos l),Real.rpow_one,mul_assoc]
    exact mul_le_mul_of_nonneg_right hC hd
  exact ⟨hg,fun x => (hg' x).trans (le_max_right _ _),profile_sup hg hv hg',
    hv,hodd,hh,hext,hh 0 (by norm_num),hag,
    ⟨⟨hs',mul_nonneg (Real.rpow_pos_of_pos (q_pos l) _).le hre,
      fun w hw x => (hsup w hw x).trans heq⟩,hR₀,hs⟩⟩

end GsqgSingular.LateProfile.Initial

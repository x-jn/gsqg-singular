module

public import GsqgSingular.StrictPeakPrescribed

@[expose] public section

/-! # Unique maximum on the angular torus and vanishing Fréchet derivatives -/

noncomputable section
open Set
open scoped ContDiff
namespace GsqgSingular.StrictPeak

open SmoothStability SmoothLimit

variable {α T : ℝ} {f : Field} {χ : Path} {v : Velocity}
  {z : Field} {M : ℝ} {A B : ℝ → ℝ}

/-- Vanishing of the coordinate words of a given length implies
vanishing of the whole multilinear differential of that order. -/
theorem vanishing {n : ℕ} (hf : SmoothPeriodic f)
    (hw : ∀ w : List Bool, w.length = n → differential w f 0 = 0) :
    iteratedFDeriv ℝ n f 0 = 0 := by
  induction n generalizing f with
  | zero =>
    rw [← norm_eq_zero,norm_iteratedFDeriv_zero]
    exact norm_eq_zero.mpr (hw [] rfl)
  | succ n ih =>
    ext1 v
    have hd := hf.1.fderiv_right (m := ∞) (by simp)
    have h (d : Bool) :
        iteratedFDeriv ℝ n (fderiv ℝ f) 0 (Fin.init v) (Spatial.dir d) = 0 := by
      have h' := ih (Decay.smooth_periodic_deriv hf (Spatial.dir d))
        (fun w he => hw (d::w) (by simp [he]))
      rw [← iteratedFDeriv_clm_apply_const_apply hd (i := n) (by simp),h',zero_apply]
    have h₁ := h false
    have h₂ := h true
    change iteratedFDeriv ℝ n (fderiv ℝ f) 0 (Fin.init v) (1,0) = 0 at h₁
    change iteratedFDeriv ℝ n (fderiv ℝ f) 0 (Fin.init v) (0,1) = 0 at h₂
    rw [iteratedFDeriv_succ_apply_right,EnergyUnique.gradient_components,h₁,h₂,
      mul_zero,mul_zero,zero_add,zero_apply]

/-- The inequality holds on the actual two-circle quotient. All derivatives
of positive order vanish at every lift of its unique maximum. -/
def TorusPeak (T : ℝ) (χ : Path) : Prop :=
  ∀ t ∈ Ico 0 T,
    (∀ z : Quotient.Torus, z ≠ 0 → Quotient.descend (χ t) z < Quotient.descend (χ t) 0) ∧
    (∀ y, χ t y = χ t 0 ↔ y ∈ range lattice) ∧
    ∀ n : ℕ, 0 < n → ∀ y ∈ range lattice, iteratedFDeriv ℝ n (χ t) y = 0

theorem During.torus (h : During T χ) (hflat : StripLimit.FlatMaximum T χ)
    (hs : ∀ s ∈ Ioo 0 T, Solves α f s χ v) : TorusPeak T χ := by
  intro t ht
  obtain ⟨s,h₁,h₂⟩ := exists_between ht.2
  have hreg := Lifetime.slice (hs s ⟨ht.1.trans_lt h₁,h₂⟩) (show t ∈ Icc 0 s from ⟨ht.1,h₁.le⟩)
  refine ⟨(Quotient.strict_iff hreg.2).mp (h t ht),(h t ht).eq_iff hreg.2,?_⟩
  rintro n hn _ ⟨k,rfl⟩
  have he := Quotient.periodic_iterated hreg.2 n 0 k
  rw [zero_add] at he
  refine he.trans (vanishing hreg ?_)
  intro w hw
  apply (hflat t ht).2 w
  rintro rfl
  simp only [List.length_nil] at hw
  exact hn.ne hw

theorem Outcome.torus (h : Outcome α T f χ v z M A B) : TorusPeak T χ :=
  h.strict.torus h.flat (fun s hs => h.maximal.solves s hs.1
    (((ENNReal.ofReal_lt_ofReal_iff h.blowup.2.1).mpr hs.2).trans_eq h.blowup.2.2.1.symm))

theorem Prescribed.torus (h : Prescribed α T f χ v M) : TorusPeak T χ :=
  h.strict.torus h.flat (fun s hs => h.maximal.solves s hs.1
    (((ENNReal.ofReal_lt_ofReal_iff h.blowup.2.1).mpr hs.2).trans_eq h.blowup.2.2.1.symm))

end GsqgSingular.StrictPeak

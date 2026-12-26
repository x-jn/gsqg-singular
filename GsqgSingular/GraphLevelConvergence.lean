/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.GraphLevelInterpolation

@[expose] public section

/-!
# Convergence in the uniform spatial derivative norm
-/

noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace GsqgSingular.GraphLevel.Estimates

variable {e h C d r : ℝ} {m : ℕ} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem Bounded.interpolation {f : Point → F} (he : 0 < e)
    (hb : Bounded (domain e) (m+2) C f) (hc : 0 ≤ C) (hh : 0 < h) (hh' : h ≤ e)
    (hr : 0 ≤ r) (ht : 2*d + C*h*h ≤ h*r)
    (hd : ∀ p ∈ domain e, ‖iteratedFDerivWithin ℝ m f (domain e) p‖ ≤ d)
    (p : Point) (hp : p ∈ domain e) :
    ‖iteratedFDerivWithin ℝ (m+1) f (domain e) p‖ ≤ r+r := by
  have hu : UniqueDiffOn ℝ (domain e) := uniqueDiffOn_univ.prod (unique_bands he)
  have h₁ := hb.reg.differentiableOn_iteratedFDerivWithin (m := m)
    (by exact_mod_cast (show m < m+2 by omega)) hu
  have h₂ := hb.reg.differentiableOn_iteratedFDerivWithin (m := m+1)
    (by exact_mod_cast (show m+1 < m+2 by omega)) hu
  rw [← norm_fderivWithin_iteratedFDerivWithin]
  refine derivative_small (fun x hx => (h₁ x hx).hasFDerivWithinAt) ?_ hd hc hh hh' hr ht p hp
  intro s hs hv x hx y hy
  have hg := hv.norm_image_sub_le_of_norm_hasFDerivWithin_le
    (s := s) (f := iteratedFDerivWithin ℝ (m+1) f (domain e))
    (f' := fderivWithin ℝ (iteratedFDerivWithin ℝ (m+1) f (domain e)) (domain e))
    (fun z hz => (h₂ z (hs hz)).hasFDerivWithinAt.mono hs)
    (fun z hz => (norm_fderivWithin_iteratedFDerivWithin (𝕜 := ℝ)).le.trans
      (hb.bound (m+2) le_rfl z (hs hz))) hx hy
  rw [iteratedFDerivWithin_succ_eq_comp_left,Function.comp_apply,Function.comp_apply,
    ← dist_eq_norm,(continuousMultilinearCurryLeftEquiv ℝ
      (fun _ : Fin (m+1) => Point) F).symm.isometry.dist_eq,dist_eq_norm] at hg
  exact hg

theorem Bounded.sub {f g : Point → ℝ} (hf : Bounded (domain e) m C f)
    (hg : Bounded (domain e) m d g) (he : 0 < e) :
    Bounded (domain e) m (C+d) (f-g) := by
  refine ⟨hf.reg.sub hg.reg,fun i hi p hp => ?_⟩
  have hu : UniqueDiffOn ℝ (domain e) := uniqueDiffOn_univ.prod (unique_bands he)
  rw [iteratedFDerivWithin_sub_apply ((hf.truncate hi).reg p hp) ((hg.truncate hi).reg p hp) hu hp]
  exact (norm_sub_le _ _).trans (add_le_add (hf.bound i hi p hp) (hg.bound i hi p hp))

variable {X : Type*} {f : X → Point → ℝ}

theorem Bounded.tendsto_zero {L : Filter X} (he : 0 < e) (hc : 0 ≤ C)
    (hb : ∀ a, Bounded (domain e) (m+1) C (f a))
    (hf : ∀ d : ℝ, 0 < d → ∀ᶠ a in L, ∀ p ∈ domain e, ‖f a p‖ ≤ d)
    (d : ℝ) (hd : 0 < d) : ∀ᶠ a in L, Bounded (domain e) m d (f a) := by
  induction m generalizing d with
  | zero =>
    filter_upwards [hf d hd] with a ha
    refine ⟨((hb a).truncate (Nat.zero_le _)).reg,?_⟩
    intro k hk p hp
    rw [Nat.eq_zero_of_le_zero hk,norm_iteratedFDerivWithin_zero]
    exact ha p hp
  | succ m ih =>
    let h := min e (d/(4*(C+1)))
    have hh : 0 < h := by unfold h; positivity
    have hh' : h ≤ e := min_le_left _ _
    have hC : h*(4*(C+1)) ≤ d :=
      (le_div_iff₀ (by positivity : 0 < 4*(C+1))).mp (min_le_right _ _)
    let b := min d (h*d/8)
    have h₂ : 2*b+C*h*h ≤ h*(d/2) := by
      have h₁ : 4*C*h ≤ d := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_right h₁ hh.le,show b ≤ h*d/8 from min_le_right _ _]
    filter_upwards [ih (fun a => (hb a).truncate (Nat.le_succ _)) b
      (by unfold b; positivity)] with a ha
    refine ⟨((hb a).truncate (Nat.le_succ _)).reg,?_⟩
    intro k hk p hp
    rcases (Nat.le_succ_iff.mp hk) with hk|hk
    · exact (ha.bound k hk p hp).trans (min_le_left _ _)
    · rw [hk]
      exact ((hb a).interpolation (r := d/2) he hc hh hh' (by positivity) h₂
        (ha.bound m le_rfl) p hp).trans_eq (by ring)

theorem Bounded.continuous [TopologicalSpace X] (he : 0 < e)
    (hb : ∀ a, Bounded (domain e) (m+1) C (f a))
    (hf : ∀ a, ∀ d : ℝ, 0 < d → ∀ᶠ b in 𝓝 a,
      ∀ p ∈ domain e, ‖f b p - f a p‖ ≤ d)
    (a : X) (d : ℝ) (hd : 0 < d) :
    ∀ᶠ b in 𝓝 a, Bounded (domain e) m d (f b - f a) :=
  Bounded.tendsto_zero he (add_nonneg (abs_nonneg C) (abs_nonneg C))
    (fun b => ((hb b).enlarge (le_abs_self _)).sub ((hb a).enlarge (le_abs_self _)) he)
    (hf a) d hd

end GsqgSingular.GraphLevel.Estimates

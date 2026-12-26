/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.PacketBudgetMaskPower
public import GsqgSingular.PacketBudgetLocalize
public import Mathlib.Topology.Algebra.InfiniteSum.Module

@[expose] public section

/-!
# Fourier reconstruction after localization

At every time and every real x, the shifted lattice series represents
the cutoff-weighted sum of the original integer-mode terms. The matrix
of phase-weighted vectors is absolutely summable, including when the
window vanishes.
-/

noncomputable section
namespace GsqgSingular.PacketBudget
open Horizontal.Capped

variable {U T E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {G : Grid} {K ρ B : ℝ} {a : ℕ} {C : ℤ → ℂ}

omit [CompleteSpace E] in
theorem shifted_phase (hK : 0 ≤ K) (hρ : 0 ≤ ρ)
    (hc : Summable (windowCost G a K ρ C)) (x : ℝ) (k : ℤ) (v : E) :
    HasSum (fun n : ℤ => GraphKernel.phase (G.freq n*x) • (C (n-k*G.N) • v))
      ((GraphKernel.phase (k*x) * expansion G C x) • v) := by
  have he : HasSum (fun n : ℤ =>
      GraphKernel.phase (G.freq (n-k*G.N)*x) * C (n-k*G.N)) (expansion G C x) := by
    simpa only [Function.comp_def,Equiv.coe_addRight,sub_eq_add_neg] using
      (Equiv.addRight (-(k*G.N:ℤ))).hasSum_iff.mpr (mask_series hK hρ hc x).2
  refine ((he.mul_left (GraphKernel.phase (k*x))).smul_const v).congr_fun fun n => ?_
  rw [mask_phase G n (k*G.N) x,G.harmonic,smul_smul,mul_assoc]

omit [CompleteSpace E] in
theorem shifted_sum (hK : 0 ≤ K) (hρ : 0 ≤ ρ)
    (hc : Summable (windowCost G a K ρ C)) (x : ℝ) (k : ℤ) (v : E) :
    let f := fun n : ℤ => GraphKernel.phase (G.freq n*x) • (C (n-k*G.N) • v)
    Summable (fun n => ‖f n‖) ∧
    ∑' n, ‖f n‖ ≤ (∑' n, windowCost G a K ρ C n) * ‖v‖ := by
  intro f
  obtain ⟨hs,he⟩ := shift_sum hc (k*G.N) ‖v‖
  have h₀ (n : ℤ) : ‖f n‖ ≤ windowCost G a K ρ C (n-k*G.N) * ‖v‖ := by
    simp only [f,norm_smul,GraphKernel.norm_phase,one_mul]
    exact mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_left (norm_nonneg _) (gridWeight_one G a hK hρ _)) (norm_nonneg _)
  have hw := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) h₀ hs
  exact ⟨hw,(hw.tsum_le_tsum h₀ hs).trans_eq he⟩

theorem reconstruct (hK : 0 ≤ K) (hρ : 0 ≤ ρ) {pitch : U → ℤ}
    {X : U → T → E} {A : U → ℤ → ℂ} {P : U → ℝ}
    (hc : ∀ w, Summable (windowCost G a K ρ (A w)))
    (hp : Summable P)
    (hP : ∀ w t, (∑' n, windowCost G a K ρ (A w) n) * ‖X w t‖ ≤ P w)
    (x : ℝ) (t : T) :
    let F := shifted G pitch A X
    let Y := fun n => GraphKernel.phase (G.freq n*x) • ∑' w, F w n t
    let Z := fun w => (GraphKernel.phase (pitch w*x) * expansion G (A w) x) • X w t
    (∀ n, Summable fun w => F w n t) ∧ Summable Y ∧ Summable Z ∧
      ∑' n, Y n = ∑' w, Z w := by
  intro F Y Z
  let f := fun w n => GraphKernel.phase (G.freq n*x) • F w n t
  have hw (w) := shifted_sum hK hρ (hc w) x (pitch w) (X w t)
  have h₀ : Summable (fun w => ∑' n, ‖f w n‖) :=
    Summable.of_nonneg_of_le (fun w => tsum_nonneg (fun _ => norm_nonneg _))
      (fun w => (hw w).2.trans (hP w t)) hp
  have h₁ : Summable (fun z : U × ℤ => ‖f z.1 z.2‖) :=
    (summable_prod_of_nonneg (fun _ => norm_nonneg _)).mpr ⟨fun w => (hw w).1,h₀⟩
  have h₂ : Summable (Function.uncurry f) := h₁.of_norm
  have h₃ (n) : Summable fun w => F w n t := by
    apply Summable.of_norm
    exact (h₁.prod_symm.prod_factor n).congr fun w => by
      change ‖f w n‖ = ‖F w n t‖
      rw [show f w n = GraphKernel.phase (G.freq n*x) • F w n t from rfl,
        norm_smul,GraphKernel.norm_phase,one_mul]
  have hrow (w) : ∑' n, f w n = Z w :=
    (shifted_phase hK hρ (hc w) x (pitch w) (X w t)).tsum_eq
  have hcol (n) : ∑' w, f w n = Y n := (h₃ n).tsum_const_smul _
  exact ⟨h₃,h₂.prod_symm.prod.congr hcol,h₂.prod.congr hrow,
    (tsum_congr hcol).symm.trans (h₂.tsum_comm.trans (tsum_congr hrow))⟩

end GsqgSingular.PacketBudget

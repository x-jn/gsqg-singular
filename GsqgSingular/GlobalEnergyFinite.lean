/- Jianuo Xu, CC BY 4.0. -/
module

public import GsqgSingular.GlobalEnergyDefs

@[expose] public section

/-!
# Ordered spatial derivatives of finite order

The finite-regularity comparison uses C⁷ spatial slices and C⁶
time derivatives. Smooth spatial equations will be approximated
at one time only, without smoothing the evolution in time.
-/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped Real ContDiff Topology
namespace GsqgSingular.GlobalEnergy

def FinReg (n : ℕ) (f : Field) : Prop := ContDiff ℝ n f ∧ Periodic f

namespace FinReg
variable {m n : ℕ} {f g : Field} {δ : ℝ} {w : Word}

theorem of_smooth (hf : SmoothPeriodic f) (n : ℕ) : FinReg n f :=
  ⟨hf.1.of_le (by simp), hf.2⟩

theorem mono (hf : FinReg n f) (h : m ≤ n) : FinReg m f :=
  ⟨hf.1.of_le (by exact_mod_cast h), hf.2⟩

theorem cont (hf : FinReg n f) : Continuous f := hf.1.continuous

theorem diff (hf : FinReg n f) (h : 0 < n) : Differentiable ℝ f :=
  hf.1.differentiable (by exact_mod_cast h.ne')

theorem add (hf : FinReg n f) (hg : FinReg n g) : FinReg n (f+g) :=
  ⟨hf.1.add hg.1, fun x k => congrArg₂ (· + ·) (hf.2 x k) (hg.2 x k)⟩

theorem sub (hf : FinReg n f) (hg : FinReg n g) : FinReg n (f-g) :=
  ⟨hf.1.sub hg.1, fun x k => congrArg₂ (· - ·) (hf.2 x k) (hg.2 x k)⟩

theorem mul (hf : FinReg n f) (hg : FinReg n g) : FinReg n (f*g) :=
  ⟨hf.1.mul hg.1, fun x k => congrArg₂ (· * ·) (hf.2 x k) (hg.2 x k)⟩

theorem smul (hf : FinReg n f) (a : ℝ) : FinReg n (a • f) :=
  ⟨contDiff_const.mul hf.1, fun x k => congrArg (a * ·) (hf.2 x k)⟩

theorem step_reg (hf : FinReg (n+1) f) (δ : ℝ) (i : Bool) :
    FinReg n (step δ i f) :=
  ⟨(hf.1.fderiv_right (m := n) (by simp)).clm_apply contDiff_const,
    fun x k => by unfold step; rw [Quotient.periodic_fderiv hf.2]⟩

theorem jet_reg (hf : FinReg n f) (δ : ℝ) (hw : m + w.length ≤ n) :
    FinReg m (jet δ w f) := by
  induction w generalizing m with
  | nil => exact hf.mono (by simpa using hw)
  | cons i w ih =>
    simp only [List.length_cons] at hw
    exact (ih (m := m+1) (by omega)).step_reg δ i

theorem jet_cont (hf : FinReg n f) (δ : ℝ) (hw : w.length ≤ n) :
    Continuous (jet δ w f) := (hf.jet_reg (w := w) (m := 0) δ (by simpa using hw)).cont

theorem jet_diff (hf : FinReg n f) (δ : ℝ) (hw : w.length < n) :
    Differentiable ℝ (jet δ w f) := (hf.jet_reg (w := w) (m := 1) δ (by omega)).diff one_pos

theorem jet_per (hf : FinReg n f) (δ : ℝ) (hw : w.length ≤ n) :
    Periodic (jet δ w f) := (hf.jet_reg (w := w) (m := 0) δ (by simpa using hw)).2

theorem add_jet (hf : FinReg n f) (hg : FinReg n g) (δ : ℝ) (hw : w.length ≤ n) :
    jet δ w (f+g) = jet δ w f + jet δ w g := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    simp only [List.length_cons] at hw
    rw [jet, ih (by omega), jet, jet]
    funext x
    unfold step
    rw [fderiv_add (hf.jet_diff (w := w) δ (by omega) x) (hg.jet_diff (w := w) δ (by omega) x)]
    rfl

theorem sub_jet (hf : FinReg n f) (hg : FinReg n g) (δ : ℝ) (hw : w.length ≤ n) :
    jet δ w (f-g) = jet δ w f - jet δ w g := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    simp only [List.length_cons] at hw
    rw [jet, ih (by omega), jet, jet]
    funext x
    unfold step
    rw [fderiv_sub (hf.jet_diff (w := w) δ (by omega) x) (hg.jet_diff (w := w) δ (by omega) x)]
    rfl

theorem scale (hf : FinReg n f) (δ : ℝ) (hw : w.length ≤ n) :
    jet δ w f = (δ ^ w.length) • jet 1 w f := by
  induction w with
  | nil => simp [jet]
  | cons i w ih =>
    simp only [List.length_cons] at hw
    rw [jet, ih (by omega), jet]
    funext x
    rw [step_apply, fderiv_const_smul (hf.jet_diff (w := w) 1 (by omega) x)]
    change δ * (δ ^ w.length * fderiv ℝ (jet 1 w f) x (axis i)) =
      δ ^ (i::w).length * step 1 i (jet 1 w f) x
    rw [step_apply, List.length_cons, pow_succ]
    ring


end FinReg

theorem periodic_bound {F : Type} [NormedAddCommGroup F] {f : Point → F}
    (hf : Continuous f) (hp : Periodic f) : ∃ A : ℝ, 0 ≤ A ∧ ∀ x, ‖f x‖ ≤ A := by
  obtain ⟨A,hA⟩ := (show IsCompact cell from isCompact_Icc).exists_bound_of_continuousOn
    hf.continuousOn
  refine ⟨|A|, abs_nonneg _, ?_⟩
  intro x
  obtain ⟨y,hy,k,rfl⟩ := Quotient.exists_cell x
  rw [hp y k]
  exact (hA _ hy).trans (le_abs_self _)

theorem periodic_uniform {f : Field} (hf : Continuous f) (hp : Periodic f) :
    UniformContinuous f := by
  let K := cell ×ˢ closedBall (0 : Point) 1
  have hK : IsCompact K :=
    (show IsCompact cell from isCompact_Icc).prod (isCompact_closedBall _ _)
  have h : Continuous (fun p : Point × Point => f (p.1 + p.2)) :=
    hf.comp (continuous_fst.add continuous_snd)
  rw [Metric.uniformContinuous_iff]
  intro ε hε
  obtain ⟨δ,hδ,hu⟩ := Metric.uniformContinuousOn_iff.mp
    (hK.uniformContinuousOn_of_continuous h.continuousOn) ε hε
  refine ⟨min δ 1, lt_min hδ one_pos, ?_⟩
  intro x y hxy
  obtain ⟨p,hp',k,hx⟩ := Quotient.exists_cell x
  let v := y - x
  have hv : dist (0 : Point) v = dist x y := by
    rw [dist_zero_left, show v = y - x from rfl, ← dist_eq_norm, dist_comm]
  have h₀ : (p,0) ∈ K := ⟨hp', mem_closedBall_self zero_le_one⟩
  have h₁ : (p,v) ∈ K := ⟨hp', by
    rw [mem_closedBall, dist_comm, hv]
    exact (lt_min_iff.mp hxy).2.le⟩
  have hd : dist (p, (0 : Point)) (p, v) < δ := by
    rw [Prod.dist_eq, dist_self, hv]
    exact max_lt hδ (lt_min_iff.mp hxy).1
  have hh := hu _ h₀ _ h₁ hd
  have hy : y = (p + v) + lattice k := by unfold v; rw [hx]; abel
  simpa only [← hp p k, ← hp (p+v) k, ← hx, ← hy, add_zero] using hh

end GsqgSingular.GlobalEnergy

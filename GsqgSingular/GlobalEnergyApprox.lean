/- Jianuo Xu, CC BY 4.0. -/
module

public import GsqgSingular.GlobalEnergyFinite
public import Mathlib.Analysis.Calculus.UniformLimitsDeriv

@[expose] public section

/-!
# Smooth approximations of a finite spatial jet

Convergence is uniform on the entire lift. The approximation index
changes the spatial scalar only, at a single instant of time.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Real ContDiff Topology
namespace GsqgSingular.GlobalEnergy

/-- Uniform limit of smooth periodic functions. -/
def Uniform (F : ℕ → Field) (f : Field) : Prop :=
  (∀ l, SmoothPeriodic (F l)) ∧ TendstoUniformly F f atTop

/-- Uniform convergence of all ordered partials through order n. -/
def Approx (n : ℕ) (F : ℕ → Field) (f : Field) : Prop :=
  FinReg n f ∧ ∀ w : Word, w.length ≤ n →
    Uniform (fun l => jet 1 w (F l)) (jet 1 w f)

variable {m n : ℕ} {F G : ℕ → Field} {f g : Field} {w : Word}

namespace Uniform

theorem reg (h : Uniform F f) : FinReg 0 f := by
  refine ⟨?_, fun x k => ?_⟩
  · rw [Nat.cast_zero, contDiff_zero]
    exact h.2.continuous (Eventually.of_forall fun l => (h.1 l).1.continuous).frequently
  · exact tendsto_nhds_unique (h.2.tendsto_at (x + lattice k))
      ((h.2.tendsto_at x).congr' (Eventually.of_forall fun l => ((h.1 l).2 x k).symm))

theorem const (hf : SmoothPeriodic f) : Uniform (fun _ => f) f :=
  ⟨fun _ => hf, Metric.tendstoUniformly_iff.mpr fun ε hε =>
    Eventually.of_forall fun _ _ => by simpa using hε⟩

theorem add (h : Uniform F f) (h' : Uniform G g) :
    Uniform (fun l => F l + G l) (f+g) :=
  ⟨fun l => add_reg (h.1 l) (h'.1 l), h.2.add h'.2⟩

theorem sub (h : Uniform F f) (h' : Uniform G g) :
    Uniform (fun l => F l - G l) (f-g) :=
  ⟨fun l => sub_reg (h.1 l) (h'.1 l), h.2.sub h'.2⟩

theorem mul (h : Uniform F f) (h' : Uniform G g) :
    Uniform (fun l => F l * G l) (f*g) := by
  let _ : CompactSpace cell := isCompact_iff_compactSpace.mp (show IsCompact cell from isCompact_Icc)
  let restrict (u : Field) (hu : Continuous u) : C(cell, ℝ) :=
    ⟨fun x => u x, hu.comp continuous_subtypeVal⟩
  have ht {Y : ℕ → Field} {y : Field} (hy : Uniform Y y) :
      Tendsto (fun l => restrict (Y l) (hy.1 l).1.continuous) atTop
        (𝓝 (restrict y hy.reg.cont)) := by
    rw [ContinuousMap.tendsto_iff_tendstoUniformly]
    exact tendstoUniformlyOn_iff_tendstoUniformly_comp_coe.mp (hy.2.tendstoUniformlyOn (s := cell))
  have hu := ContinuousMap.tendsto_iff_tendstoUniformly.mp ((ht h).mul (ht h'))
  refine ⟨fun l => mul_reg (h.1 l) (h'.1 l), Metric.tendstoUniformly_iff.mpr ?_⟩
  intro ε hε
  filter_upwards [Metric.tendstoUniformly_iff.mp hu ε hε] with l hl
  intro x
  obtain ⟨p,hp,k,rfl⟩ := Quotient.exists_cell x
  rw [(h.reg.mul h'.reg).2 p k, (mul_reg (h.1 l) (h'.1 l)).2 p k]
  exact hl ⟨p,hp⟩

theorem smul (h : Uniform F f) (a : ℝ) :
    Uniform (fun l => a • F l) (a • f) :=
  (const (f := fun _ => a) ⟨contDiff_const, fun _ _ => rfl⟩).mul h

theorem integral (h : Uniform F f) :
    Tendsto (fun l => ∫ x in cell, F l x) atTop (𝓝 (∫ x in cell, f x)) := by
  obtain ⟨A,_,hA⟩ := periodic_bound h.reg.cont h.reg.2
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => A+1)
    (Eventually.of_forall fun l => (h.1 l).1.continuous.aestronglyMeasurable) ?_
    (continuousOn_const.integrableOn_compact (show IsCompact cell from isCompact_Icc))
    (Eventually.of_forall h.2.tendsto_at)
  filter_upwards [Metric.tendstoUniformly_iff.mp h.2 1 one_pos] with l hl
  filter_upwards with x
  have hd := (hl x).le
  rw [dist_eq_norm] at hd
  calc
    ‖F l x‖ = ‖f x - (f x - F l x)‖ := by rw [sub_sub_cancel]
    _ ≤ A + 1 := (norm_sub_le _ _).trans (add_le_add (hA x) hd)

end Uniform


namespace Approx

theorem uniform (h : Approx n F f) : Uniform F f := h.2 [] (Nat.zero_le _)

theorem mono (h : Approx n F f) (hm : m ≤ n) : Approx m F f :=
  ⟨h.1.mono hm, fun w hw => h.2 w (hw.trans hm)⟩

theorem const (hf : SmoothPeriodic f) (n : ℕ) : Approx n (fun _ => f) f :=
  ⟨FinReg.of_smooth hf _, fun w _ => Uniform.const (jet_reg hf _ w)⟩

theorem add (h : Approx n F f) (h' : Approx n G g) :
    Approx n (fun l => F l + G l) (f+g) := by
  refine ⟨h.1.add h'.1, fun w hw => ?_⟩
  have hh (l : ℕ) := jet_add (h.uniform.1 l) (h'.uniform.1 l) 1 w
  simp_rw [h.1.add_jet h'.1 1 hw, hh]
  exact (h.2 w hw).add (h'.2 w hw)

theorem sub (h : Approx n F f) (h' : Approx n G g) :
    Approx n (fun l => F l - G l) (f-g) := by
  refine ⟨h.1.sub h'.1, fun w hw => ?_⟩
  have hh (l : ℕ) := jet_sub (h.uniform.1 l) (h'.uniform.1 l) 1 w
  simp_rw [h.1.sub_jet h'.1 1 hw, hh]
  exact (h.2 w hw).sub (h'.2 w hw)

theorem step_approx (h : Approx (n+1) F f) (i : Bool) :
    Approx n (fun l => step 1 i (F l)) (step 1 i f) := by
  refine ⟨h.1.step_reg 1 i, fun w hw => ?_⟩
  simp_rw [← jet_snoc]
  exact h.2 _ (by simpa using hw)

theorem scaled (h : Approx n F f) (δ : ℝ) (hw : w.length ≤ n) :
    Uniform (fun l => jet δ w (F l)) (jet δ w f) := by
  have hh (l : ℕ) := jet_scale (h.uniform.1 l) δ w
  simp_rw [h.1.scale δ hw, hh]
  exact (h.2 w hw).smul _

private def linear (a b : ℝ) : Point →L[ℝ] ℝ :=
  a • ContinuousLinearMap.fst ℝ ℝ ℝ + b • ContinuousLinearMap.snd ℝ ℝ ℝ

private theorem components (f : Field) (x : Point) :
    linear (step 1 false f x) (step 1 true f x) = fderiv ℝ f x := by
  apply ContinuousLinearMap.ext
  intro y
  rw [EnergyUnique.gradient_components (fderiv ℝ f x)]
  change step 1 false f x * y.1 + step 1 true f x * y.2 = _
  simp only [step_apply, axis, one_mul]
  ring

private theorem linear_lipschitz (a b c d : ℝ) :
    dist (linear a b) (linear c d) ≤ dist a c + dist b d := by
  rw [dist_eq_norm, dist_eq_norm, dist_eq_norm,
    show linear a b - linear c d = linear (a-c) (b-d) by
      apply ContinuousLinearMap.ext
      intro y
      change (a*y.1 + b*y.2) - (c*y.1 + d*y.2) = (a-c)*y.1 + (b-d)*y.2
      ring, linear]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul]
  exact add_le_add (mul_le_of_le_one_right (norm_nonneg _)
    (ContinuousLinearMap.norm_fst_le ℝ ℝ ℝ))
    (mul_le_of_le_one_right (norm_nonneg _) (ContinuousLinearMap.norm_snd_le ℝ ℝ ℝ))

private theorem gradient {g k : Field} (h : Uniform F f)
    (ha : Uniform (fun l => step 1 false (F l)) g)
    (hb : Uniform (fun l => step 1 true (F l)) k) (x : Point) :
    HasFDerivAt f (linear (g x) (k x)) x := by
  have hL : TendstoUniformly (fun l => fderiv ℝ (F l))
      (fun y => linear (g y) (k y)) atTop := by
    apply Metric.tendstoUniformly_iff.mpr
    intro ε hε
    filter_upwards [Metric.tendstoUniformly_iff.mp ha.2 (ε/2) (half_pos hε),
      Metric.tendstoUniformly_iff.mp hb.2 (ε/2) (half_pos hε)] with l hl hl'
    intro y
    rw [← components (F l)]
    exact (linear_lipschitz _ _ _ _).trans_lt ((add_lt_add (hl y) (hl' y)).trans_eq
      (add_halves ε))
  refine hasFDerivAt_of_tendstoUniformlyOnFilter
    (hL.tendstoUniformlyOnFilter.mono_right le_top) ?_
    (Eventually.of_forall fun y => h.2.tendsto_at y)
  exact Eventually.of_forall fun r => ((h.1 r.1).1.differentiable (by simp) r.2).hasFDerivAt


/-- Pointwise limits of the derivatives are identified by the
uniform convergence theorem for Fréchet derivatives. This avoids
any unproved interchange of differentiation and singular integration. -/
theorem succ (h : Uniform F f)
    (hD : ∀ i, ∃ g, Approx n (fun l => step 1 i (F l)) g) :
    Approx (n+1) F f := by
  obtain ⟨a,ha⟩ := hD false
  obtain ⟨b,hb⟩ := hD true
  have hd := gradient h ha.uniform hb.uniform
  have he : fderiv ℝ f = fun x => linear (a x) (b x) := funext fun x => (hd x).fderiv
  have hc : ContDiff ℝ (↑(n+1:ℕ)) f := by
    rw [Nat.cast_succ, contDiff_succ_iff_fderiv]
    refine ⟨fun x => (hd x).differentiableAt, by simp, ?_⟩
    rw [he]
    exact (ha.1.1.smul contDiff_const).add (hb.1.1.smul contDiff_const)
  have hd' (i : Bool) : Approx n (fun l => step 1 i (F l)) (step 1 i f) := by
    cases i
    · rw [show step 1 false f = a by funext x; simp [step_apply, axis, he, linear]]
      exact ha
    · rw [show step 1 true f = b by funext x; simp [step_apply, axis, he, linear]]
      exact hb
  refine ⟨⟨hc, h.reg.2⟩, ?_⟩
  intro w hw
  induction w using List.reverseRecOn with
  | nil => exact h
  | append_singleton w i _ =>
    simp_rw [jet_snoc]
    exact (hd' i).2 w (by simpa using hw)

theorem mul (h : Approx n F f) (h' : Approx n G g) :
    Approx n (fun l => F l * G l) (f*g) := by
  induction n generalizing F G f g with
  | zero =>
    refine ⟨h.1.mul h'.1, ?_⟩
    intro w hw
    have : w = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hw)
    subst w
    exact h.uniform.mul h'.uniform
  | succ n ih =>
    refine succ (h.uniform.mul h'.uniform) ?_
    intro i
    have h₁ := ih (h.step_approx i) (h'.mono (Nat.le_succ _))
    have h₂ := ih (h.mono (Nat.le_succ _)) (h'.step_approx i)
    have he (l : ℕ) := step_mul (h.uniform.1 l) (h'.uniform.1 l) 1 i
    simp_rw [he]
    exact ⟨_,h₁.add h₂⟩

theorem smul (h : Approx n F f) (a : ℝ) :
    Approx n (fun l => a • F l) (a • f) :=
  (const (f := fun _ => a) ⟨contDiff_const, fun _ _ => rfl⟩ n).mul h

theorem scaled_step (h : Approx (n+1) F f) (δ : ℝ) (i : Bool) :
    Approx n (fun l => step δ i (F l)) (step δ i f) := by
  have he (g : Field) : step δ i g = δ • step 1 i g := by
    funext x
    simp only [step_apply, Pi.smul_apply, smul_eq_mul, one_mul]
  simp_rw [he]
  exact (h.step_approx i).smul δ

theorem pairing (h : Approx n F f) (h' : Approx n G g) (δ : ℝ) (hw : w.length ≤ n) :
    Tendsto (fun l => pair (jet δ w (F l)) (jet δ w (G l))) atTop
      (𝓝 (pair (jet δ w f) (jet δ w g))) :=
  ((h.scaled δ hw).mul (h'.scaled δ hw)).integral

theorem energy_limit (h : Approx 6 F f) (δ : ℝ) :
    Tendsto (fun l => energy δ (F l)) atTop (𝓝 (energy δ f)) := by
  unfold energy
  refine (tendsto_finsetSum _ (fun w hw => ?_)).div_const _
  simpa only [pair, LocalComparison.mass, sq] using h.pairing h δ (indices_length hw)

theorem size_limit (h : Approx 6 F f) (δ : ℝ) :
    Tendsto (fun l => size δ (F l)) atTop (𝓝 (size δ f)) :=
  (h.energy_limit δ).sqrt

theorem bounded {B ε δ : ℝ} (h : Approx n F f) (hb : SupBound δ n f B) (hε : 0 < ε) :
    ∀ᶠ l in atTop, SupBound δ n (F l) (B+ε) := by
  have he : ∀ᶠ l in atTop, ∀ w ∈ words n, ∀ x,
      dist (jet δ w f x) (jet δ w (F l) x) < ε :=
    (eventually_all_finset _).mpr fun w hw =>
      Metric.tendstoUniformly_iff.mp (h.scaled δ (mem_words.mp hw)).2 ε hε
  filter_upwards [he] with l hl
  intro w hw x
  have hd := (hl w (mem_words.mpr hw) x).le
  rw [Real.dist_eq] at hd
  calc
    _ = |jet δ w f x - (jet δ w f x - jet δ w (F l) x)| := by rw [sub_sub_cancel]
    _ ≤ B + ε := (abs_sub _ _).trans (add_le_add (hb _ hw x) hd)

end Approx
end GsqgSingular.GlobalEnergy

/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.EarlyEnergyJets
public import GsqgSingular.EarlyKernelLocality
public import GsqgSingular.GlobalEnergyFrame

@[expose] public section

/-!
# Bilinear error in the central gluing identity

The interaction is estimated on a square by values and derivatives on
the square enlarged by exactly the short kernel radius. The compact
velocity of younger layers can be arbitrarily large. On the support
of its coefficient only the smooth part of that velocity is needed.
-/

noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace GsqgSingular.BareGlue
open GlobalEnergy (Word step jet jet_snoc)
open EarlyEnergy EarlyKernel
open PV.Convolution (component)

variable {R D α d ν A B C H V : ℝ} {n : ℕ} {w : Word} {x : Point}
variable {f g v p q r : Field} {U Y : Point → Point}

def JetBound (R : ℝ) (n : ℕ) (f : Field) (A : ℝ) : Prop :=
  ∀ w : Word, w.length ≤ n → ∀ x, ‖x‖ ≤ R → |jet 1 w f x| ≤ A

theorem dual_add (L M : Point →L[ℝ] ℝ) (x : Point) : (L+M) x = L x + M x := rfl

theorem dual_sub (L M : Point →L[ℝ] ℝ) (x : Point) : (L-M) x = L x - M x := rfl

def advect (U : Point → Point) (f : Field) : Field :=
  fun x => fderiv ℝ f x (U x)

def interaction (α d ν : ℝ) (f g : Field) : Field :=
  ν • advect (Kd α d f) g

def material (α d ν : ℝ) (U : Point → Point) (f p : Field) : Field :=
  p + advect (U + ν • Kd α d f) f

theorem JetBound.mono (h : JetBound R n f A) (hb : A ≤ B) :
    JetBound R n f B :=
  fun w hw x hx => (h w hw x hx).trans hb

theorem JetBound.lower (h : JetBound R n f A) {m : ℕ} (hm : m ≤ n) (hd : D ≤ R) :
    JetBound D m f A :=
  fun w hw x hx => h w (hw.trans hm) x (hx.trans hd)

theorem JetBound.congr (h : JetBound R n f A)
    (he : ∀ x, ‖x‖ ≤ R → g =ᶠ[𝓝 x] f) : JetBound R n g A := by
  intro w hw x hx
  rw [GlobalEnergy.jet_local (he _ hx)]
  exact h _ hw _ hx

theorem JetBound.add (h : JetBound R n f A) (k : JetBound R n g B)
    (hf : ContDiff ℝ n f) (hg : ContDiff ℝ n g) : JetBound R n (f+g) (A+B) := by
  intro w hw x hx
  rw [jet_add hf hg hw, Pi.add_apply]
  exact (abs_add_le _ _).trans (add_le_add (h w hw x hx) (k w hw x hx))

theorem JetBound.sub (h : JetBound R n f A) (k : JetBound R n g B)
    (hf : ContDiff ℝ n f) (hg : ContDiff ℝ n g) : JetBound R n (f-g) (A+B) := by
  intro w hw x hx
  rw [jet_sub hf hg hw, Pi.sub_apply]
  exact (abs_sub _ _).trans (add_le_add (h w hw x hx) (k w hw x hx))

theorem JetBound.smul (h : JetBound R n f A) (hf : ContDiff ℝ n f) (c : ℝ) :
    JetBound R n (c • f) (|c| * A) := by
  intro w hw x hx
  rw [jet_smul hf hw c, Pi.smul_apply, smul_eq_mul, abs_mul]
  exact mul_le_mul_of_nonneg_left (h _ hw _ hx) (abs_nonneg _)

private theorem add_reg (hf : ContDiff ℝ n f) (hg : ContDiff ℝ n g) :
    ContDiff ℝ n (f+g) := hf.add hg

private theorem mul_reg (hf : ContDiff ℝ n f) (hg : ContDiff ℝ n g) :
    ContDiff ℝ n (f*g) := hf.mul hg

private theorem smul_reg (hf : ContDiff ℝ n f) (a : ℝ) :
    ContDiff ℝ n (a • f) := contDiff_const.mul hf

theorem JetBound.derivative (h : JetBound R (n+1) f A) (i : Bool) :
    JetBound R n (step 1 i f) A := by
  intro w hw x hx
  rw [← jet_snoc]
  exact h _ (by simpa using hw) _ hx

theorem JetBound.prod (h : JetBound R n f A) (k : JetBound R n g B)
    (hf : ContDiff ℝ n f) (hg : ContDiff ℝ n g) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    JetBound R n (f*g) (2^n*(A*B)) := by
  intro w hw x hx
  induction w using List.reverseRecOn generalizing n f g with
  | nil =>
    rw [jet,Pi.mul_apply,abs_mul]
    exact (mul_le_mul (h [] (Nat.zero_le _) x hx) (k [] (Nat.zero_le _) x hx)
      (abs_nonneg _) hA).trans
        (le_mul_of_one_le_left (by positivity) (one_le_pow₀ one_le_two))
  | append_singleton w i ih =>
    cases n with
    | zero => simp at hw
    | succ n =>
      have hl : w.length ≤ n := by simpa using hw
      have hf' : ContDiff ℝ n f := hf.of_le (by simp)
      have hg' : ContDiff ℝ n g := hg.of_le (by simp)
      have h₁ := ih (h.derivative i) (k.lower (Nat.le_succ _) le_rfl)
        (step_reg hf i) hg' hl
      have h₂ := ih (h.lower (Nat.le_succ _) le_rfl) (k.derivative i)
        hf' (step_reg hg i) hl
      rw [jet_snoc,step_mul (hf.differentiable (by simp)) (hg.differentiable (by simp)),
        jet_add (mul_reg (step_reg hf i) hg') (mul_reg hf' (step_reg hg i)) hl,Pi.add_apply]
      exact ((abs_add_le _ _).trans (add_le_add h₁ h₂)).trans_eq (by ring)

theorem component_bound (i : Bool) (x : Point) : |component i x| ≤ ‖x‖ := by
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
  cases i
  · exact le_max_left _ _
  · exact le_max_right _ _

theorem component_regular (h : ContDiff ℝ n U) (i : Bool) :
    ContDiff ℝ n (fun x => component i (U x)) := by
  cases i
  · exact h.fst
  · exact h.snd

/-- This estimate uses one derivative beyond the order on the left.
It has no dependence on the length d. -/
theorem JetBound.local_Kd (h : JetBound D (n+1) f A) (hA : 0 ≤ A)
    (ha : 1 < α) (hb : α < 2) (hd : 0 < d) (hD : R+d ≤ D)
    (hf : ContDiff ℝ (n+1 : ℕ) f) (i : Bool) :
    JetBound R n (fun x => component i (Kd α d f x)) (cost α * (2*A)) := by
  intro w hw x hx
  rw [Kd_jet ha hb hd hf i (show w.length < n+1 by omega)]
  have h₀ (y : Point) (hy : ‖x-y‖ ≤ d) : ‖y‖ ≤ D := by
    have hy' := norm_sub_le x (x-y)
    rw [sub_sub_cancel] at hy'
    exact hy'.trans ((add_le_add hx hy).trans hD)
  refine (component_bound i _).trans (Kd_pointwise ha hb hd ?_ hA
    (fun y hy => h w (by omega) y (h₀ y hy)) ?_)
  · simpa using (jet_reg (m := 1) (w := w) hf (by omega))
  · intro j y hy
    exact h (j::w) (by simpa using hw) y (h₀ y hy)

theorem advect_eq (U : Point → Point) (g : Field) :
    advect U g = (fun x => component false (U x)) * step 1 false g +
      (fun x => component true (U x)) * step 1 true g := by
  funext x
  rw [advect, EnergyUnique.gradient_components]
  simp [component, step, GlobalEnergy.axis]

theorem advect_regular (hu : ContDiff ℝ n U) (hg : ContDiff ℝ (n+1 : ℕ) g) :
    ContDiff ℝ n (advect U g) := by
  rw [advect_eq]
  exact add_reg (mul_reg (component_regular hu _) (step_reg hg _))
    (mul_reg (component_regular hu _) (step_reg hg _))

theorem interaction_regular (ha : 1 < α) (hb : α < 2) (hd : 0 < d)
    (hf : ContDiff ℝ (n+1 : ℕ) f) (hg : ContDiff ℝ (n+1 : ℕ) g) (ν : ℝ) :
    ContDiff ℝ n (interaction α d ν f g) :=
  smul_reg (advect_regular (Kd_regular ha hb hd hf) hg) ν

theorem advect_bound (hu : ContDiff ℝ n U) (hg : ContDiff ℝ (n+1 : ℕ) g)
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (h : ∀ i, JetBound R n (fun x => component i (U x)) A)
    (k : JetBound R (n+1) g B) :
    JetBound R n (advect U g) (2^(n+1)*(A*B)) := by
  rw [advect_eq, pow_succ, mul_right_comm, mul_two]
  exact ((h false).prod (k.derivative false) (component_regular hu _) (step_reg hg _) hA hB).add
    ((h true).prod (k.derivative true) (component_regular hu _) (step_reg hg _) hA hB)
    (mul_reg (component_regular hu _) (step_reg hg _))
    (mul_reg (component_regular hu _) (step_reg hg _))

theorem interaction_bound (ha : 1 < α) (hb : α < 2) (hd : 0 < d) (hD : R+d ≤ D)
    (hf : ContDiff ℝ (n+1 : ℕ) f) (hg : ContDiff ℝ (n+1 : ℕ) g)
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (h : JetBound D (n+1) f A) (k : JetBound D (n+1) g B) (ν : ℝ) :
    JetBound R n (interaction α d ν f g) (2^(n+2) * cost α * |ν| * A * B) := by
  have hc := cost_pos ha
  have hu := Kd_regular ha hb hd hf
  apply JetBound.mono
    ((advect_bound hu hg (by positivity : 0 ≤ cost α * (2*A)) hB
      (h.local_Kd hA ha hb hd hD hf) (k.lower le_rfl (by linarith))).smul
      (advect_regular hu hg) ν)
  exact le_of_eq (by ring)

theorem Kd_sub (ha : 1 < α) (hb : α < 2) (hd : 0 < d)
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) :
    Kd α d (f-g) = Kd α d f - Kd α d g := by
  have h := Kd_add ha hb hd (show ContDiff ℝ 1 (f-g) from hf.sub hg) hg
  rw [sub_add_cancel] at h
  exact eq_sub_iff_add_eq.mpr h.symm

/-- The exact gluing identity with both cross terms, using the actual
principal-value velocity. No PDE is imposed on the input time rates. -/
theorem material_add (ha : 1 < α) (hb : α < 2) (hd : 0 < d)
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) (hv : ContDiff ℝ 1 v)
    (ν : ℝ) (U Y : Point → Point) (p q r : Field) :
    material α d ν (U+Y) (f+v) (p+r) =
      material α d ν U f p + material α d ν (U+Y) (g+v) (q+r) -
      material α d ν U g q + interaction α d ν v (f-g) +
      interaction α d ν (f-g) v + advect Y (f-g) := by
  funext x
  have h₁ := hf.differentiable (by norm_num) x
  have h₂ := hg.differentiable (by norm_num) x
  have h₃ := hv.differentiable (by norm_num) x
  simp only [material, interaction, advect, Kd_add ha hb hd hf hv, Kd_add ha hb hd hg hv,
    Kd_sub ha hb hd hf hg, fderiv_add h₁ h₃, fderiv_add h₂ h₃, fderiv_sub h₁ h₂,
    Pi.add_apply, Pi.sub_apply, Pi.smul_apply, dual_add,
    dual_sub, map_add, map_sub, map_smul, smul_eq_mul]
  ring

/-- The outer layers may extend indefinitely in the horizontal
direction. Only their vertical separation in this square is used. -/
theorem young_zero (hRD : R < D) (hx : ‖x‖ ≤ R)
    (hy : ∀ y, ‖y‖ ≤ D → Y y ≠ 0 → |y.2| < 1/2)
    (hfg : ∀ y, ‖y‖ ≤ D → |y.2| ≤ 1/2 → f y = g y) :
    advect Y (f-g) =ᶠ[𝓝 x] 0 := by
  filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds (hx.trans_lt hRD))]
    with y hny
  change fderiv ℝ (f-g) y (Y y) = 0
  by_cases hz : Y y = 0
  · rw [hz, map_zero]
  have h₁ : |y.2| < 1/2 := hy y hny.le hz
  have hgerm : f-g =ᶠ[𝓝 y] (0 : Field) := by
    filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds hny),
      continuous_snd.abs.continuousAt.eventually (gt_mem_nhds h₁)] with z hdz hz₂
    exact sub_eq_zero.mpr (hfg z hdz.le hz₂.le)
  rw [hgerm.fderiv_eq]
  simp

/-- One-step residual estimate. The three input errors are the bare
residual, the full wave residual and the slow residual, in that order.
The price of the gluing terms is linear in the small bare discrepancy. -/
theorem material_bound {Yf : Point → Point} {E : ℝ} (ha : 1 < α) (hb : α < 2) (hd : 0 < d) (hD : R+d ≤ D)
    (hf : ContDiff ℝ (n+1 : ℕ) f) (hg : ContDiff ℝ (n+1 : ℕ) g)
    (hv : ContDiff ℝ (n+1 : ℕ) v) (hH : 0 ≤ H) (hV : 0 ≤ V)
    (hj : JetBound D (n+1) (f-g) H) (hw : JetBound D (n+1) v V)
    (hy : ∀ y, ‖y‖ ≤ D → 1/2 ≤ |y.2| → Y y = Yf y)
    (hyf : ContDiff ℝ n Yf) (he : 0 ≤ E)
    (hye : ∀ i, JetBound R n (fun x => component i (Yf x)) E)
    (hfg : ∀ y, ‖y‖ ≤ D → |y.2| ≤ 1/2 → f y = g y)
    (h₀ : ContDiff ℝ n (material α d ν U f p))
    (h₁ : ContDiff ℝ n (material α d ν (U+Y) (g+v) (q+r)))
    (h₂ : ContDiff ℝ n (material α d ν U g q))
    (hB : JetBound R n (material α d ν U f p) A)
    (hW : JetBound R n (material α d ν (U+Y) (g+v) (q+r)) B)
    (hS : JetBound R n (material α d ν U g q) C) :
    JetBound R n (material α d ν (U+Y) (f+v) (p+r))
      (A+B+C + 2^(n+3) * cost α * |ν| * H * V + 2^(n+1)*(E*H)) := by
  have hj' : ContDiff ℝ (n+1 : ℕ) (f-g) := hf.sub hg
  have h₃ := interaction_regular ha hb hd hv hj' ν
  have h₄ := interaction_regular ha hb hd hj' hv ν
  have e₁ := interaction_bound ha hb hd hD hv hj' hV hH hw hj ν
  have e₂ := interaction_bound ha hb hd hD hj' hv hH hV hj hw ν
  have e₀ := (hB.add hW h₀ h₁).sub hS (add_reg h₀ h₁) h₂
  have ex := (e₀.add e₁ ((add_reg h₀ h₁).sub h₂) h₃).add e₂
    (add_reg ((add_reg h₀ h₁).sub h₂) h₃) h₄
  have e₃ := advect_bound hyf hj' he hH hye (hj.lower le_rfl (by linarith))
  have hxx := ex.add e₃
    (add_reg (add_reg ((add_reg h₀ h₁).sub h₂) h₃) h₄) (advect_regular hyf hj')
  have hn : ∀ y, ‖y‖ ≤ D → (Y-Yf) y ≠ 0 → |y.2| < 1/2 :=
    fun y hdy hny => lt_of_not_ge fun h => hny (sub_eq_zero.mpr (hy y hdy h))
  refine (hxx.mono (by exact le_of_eq (by ring))).congr ?_
  intro x hx
  rw [material_add (q := q) ha hb hd (hf.of_le (by simp)) (hg.of_le (by simp))
    (hv.of_le (by simp))]
  filter_upwards [young_zero (by linarith : R < D) hx hn hfg] with y h
  change fderiv ℝ (f-g) y (Y y - Yf y) = 0 at h
  rw [map_sub,sub_eq_zero] at h
  simp only [Pi.add_apply, advect, h]

end GsqgSingular.BareGlue

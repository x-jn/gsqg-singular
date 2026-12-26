/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.MovingProfileVariation

@[expose] public section

/-!
# Terminal variation from estimates on the moving graph

This route to the matrix continuity bound uses the time derivative
at fixed graph coordinate and the horizontal graph derivative.
It accounts explicitly for the motion of λX at fixed physical X.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff Topology
namespace GsqgSingular.MovingProfile

open StripTimes PacketBudget TimeChange LaterStretch
open GraphLevel (signedDensity scalarPath Admissible Event shape bands)
open FirstProfile (column_compare supported vertical_half)
open OldField (graph_eq)

variable {α a T τ l e B D P G c C S f H r X y u t : ℝ}
  {p v lam χ b bstar g : ℝ → ℝ} {Z : Event → ℝ} {W : Path}

theorem moving_column (A : Admissible e (Icc a T) p Z)
    (ht : t ∈ Icc a T) (hy : y ∈ bands e)
    (hl : HasDerivWithinAt lam (-2*χ t*lam t) (Icc a T) t) (X : ℝ) :
    HasDerivWithinAt (fun w => Z ((w,lam w*X),y))
      (fderivWithin ℝ Z (shape (Icc a T) (bands e)) ((t,lam t*X),y)
        ((1,-2*χ t*lam t*X),0)) (Icc a T) t := by
  have hh := (A.smooth.differentiableOn one_ne_zero _ ⟨⟨ht,trivial⟩,hy⟩ :
    DifferentiableWithinAt ℝ Z (shape (Icc a T) (bands e)) ((t,lam t*X),y))
  exact hh.hasFDerivWithinAt.comp_hasDerivWithinAt (t := shape (Icc a T) (bands e)) t
    (((hasDerivWithinAt_id t _).prodMk (hl.mul_const X)).prodMk
      (hasDerivWithinAt_const t (Icc a T) y))
    (fun _ hx => ⟨⟨hx,trivial⟩,hy⟩)

theorem column_direction {x h k : ℝ} (F : Event →L[ℝ] ℝ)
    (hr : 0 ≤ r) (hu : |h| ≤ u)
    (h₁ : |F ((1,0),0)| ≤ r*u) (h₂ : |k*F ((0,1),0)| ≤ r) :
    |F ((1,-2*h*k*x),0)| ≤ 2*r*(1+|x|)*u := by
  have hv := (abs_nonneg _).trans hu
  have hm : F ((1,-2*h*k*x),0) = F ((1,0),0) + (-2*h*x) * (k*F ((0,1),0)) := by
    have he : (((1,-2*h*k*x),0) : Event) =
        ((1,0),0) + (-2*h*x*k) • (((0,1),0) : Event) := by
      ext <;> simp
      ring
    rw [he,map_add,map_smul,smul_eq_mul]
    ring
  rw [hm]
  refine (abs_add_le _ _).trans ((add_le_add h₁ (d := 2*u*|x| * r) ?_).trans ?_)
  · rw [abs_mul,abs_mul,abs_mul,abs_neg,abs_of_pos zero_lt_two]
    exact mul_le_mul (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hu zero_le_two) (abs_nonneg _)) h₂ (abs_nonneg _)
      (by positivity)
  · linarith only [mul_nonneg hr hv]

def terminalGraph (α l e D a T τ : ℝ) (v lam : ℝ → ℝ) (Z : Event → ℝ) : Prop :=
  ∀ t ∈ Icc a T, clock T v t ∈ lateRange τ (nextScale l) →
    ∀ X, |X| ≤ radius α 20 l → ∀ y ∈ bands e,
      let F := fderivWithin ℝ Z (shape (Icc a T) (bands e)) ((t,lam t*X),y)
      |F ((1,0),0)| ≤ D*start l*v t ∧ |lam t*F ((0,1),0)| ≤ D*start l

theorem graph_variation (hl : 0 < l) (hD : 0 ≤ D) (hB : 0 ≤ B)
    (hb : ∀ y, |p y| ≤ B)
    (A : Admissible e (Icc a T) p Z) (heq : EqOn W (scalarPath p lam Z) (Icc a T))
    (h : Change a T v)
    (hχ : ∀ t ∈ Icc a T, clock T v t ∈ lateRange τ (nextScale l) → |χ t| ≤ v t)
    (hd : ∀ t ∈ Icc a T, HasDerivWithinAt lam (-2*χ t*lam t) (Icc a T) t)
    (hZ : terminalGraph α l e D a T τ v lam Z) :
    terminalVariation α l (16*B*D) a T τ v W := by
  have hL : 0 < nextScale l := Real.rpow_pos_of_pos hl _
  have hr : 0 < start l := Real.rpow_pos_of_pos hL _
  intro t ht w hw ht' hw' z hz
  let η := 2*(D*start l)*(1+|z.1|)*|clock T v t-clock T v w|
  have hη : 0 ≤ η := by unfold η; positivity
  have hx : |z.1| ≤ radius α 20 l := (norm_fst_le z).trans hz
  have h₁ (y : ℝ) (hy : y ∈ bands e) :
      |Z ((t,lam t*z.1),y)-Z ((w,lam w*z.1),y)| ≤ η := by
    let F := fun s => fderivWithin ℝ Z (shape (Icc a T) (bands e))
      ((s,lam s*z.1),y) ((1,-2*χ s*lam s*z.1),0)
    refine time_difference (g := fun s => Z ((s,lam s*z.1),y)) (g' := F)
      (D := 2*(D*start l)*(1+|z.1|)) h ordConnected_Icc ht hw ht' hw' ?_
    intro s hs hs'
    obtain ⟨hu,hv⟩ := hZ s hs hs' _ hx _ hy
    exact ⟨moving_column A hs hy (hd _ hs) _,
      column_direction _ (mul_nonneg hD hr.le) (hχ _ hs hs') hu hv⟩
  rw [heq ht,heq hw]
  simp only [scalarPath,graph_eq]
  refine (column_compare (u := fun y => Z ((t,lam t*z.1),y))
    (v := fun y => Z ((w,lam w*z.1),y)) (Y := z.2) hB hη hb
    (fun y k hy hk => vertical_half A ht (lam t*z.1) y (supported A hy) k (supported A hk))
    (fun y hy => h₁ y (supported A hy)) (A.integrable_levels ht (lam t*z.1) z.2)
    (A.integrable_levels hw (lam w*z.1) z.2)).trans_eq ?_
  unfold η
  ring

/-- The ratio bound follows directly from the lower shear and the late
clock estimate. It does not require a separate bound for v⁻¹. -/
theorem ratio_small (h₂ : H2 a T c C P l χ b bstar)
    (h : Late a T α C l (q l) S f g b bstar v H)
    (hc : 0 < c) (hC : 1 ≤ C) (hP : 1 ≤ P) (hl : 1 ≤ l)
    (hQ : 4*C^2/c ≤ q l) (ht : t ∈ Icc a T)
    (hwin : clock T v t ∈ Icc (-2*S) 0) : |χ t| ≤ v t := by
  have hq := q_pos l
  have hv := h.rescale.pos _ ht
  obtain ⟨hp,hp'⟩ := h₂.strain_range hl hc hC hP ht
  have hn := h.near _ hwin
  dsimp only at hn
  rw [h.rescale.left ht] at hn
  rw [abs_of_pos hp]
  refine hp'.trans ?_
  have hC' := zero_lt_one.trans_le hC
  have h₀ : c*P*q l ≤ 4*C*v t := by
    have he := (h₂.shear t ht).1.trans ((div_le_iff₀ hv).mp hn)
    rw [div_mul_eq_mul_div] at he
    exact (le_div_iff₀ hq).mp he
  have hL := mul_le_mul_of_nonneg_right ((div_le_iff₀ hc).mp hQ)
    (zero_le_one.trans hP)
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 4*C)
  linarith only [h₀,hL]

theorem ratio_eventual (hc : 0 < c) (hC : 1 ≤ C) :
    ∀ᶠ l : ℝ in atTop, ∀ {a T α S f H τ P : ℝ} {g b bstar v χ : ℝ → ℝ}, 1 ≤ P →
      H2 a T c C P l χ b bstar →
      Late a T α C l (q l) S f g b bstar v H →
      0 ≤ τ → 2*τ*(nextScale l)^40 ≤ S →
      ∀ t ∈ Icc a T, clock T v t ∈ lateRange τ (nextScale l) → |χ t| ≤ v t := by
  filter_upwards [eventually_ge_atTop (1:ℝ),tendsto_q.eventually_ge_atTop (4*C^2/c)]
    with l hl hQ
  intro a T α S f H τ P g b bstar v χ hP h₂ h hτ hs t ht hx
  have hL := zero_lt_one.trans_le hl
  have hS := (show 0 ≤ 2*τ*(nextScale l)^40 by positivity).trans hs
  exact ratio_small h₂ h hc hC hP hl hQ ht
    ⟨by linarith only [hs,hS,hx.1],hx.2⟩

end GsqgSingular.MovingProfile
end

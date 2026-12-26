/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.EarlyProfileDomains
public import GsqgSingular.EarlyEnergyMixed

@[expose] public section

/-!
# Parameter continuity through finite order on moving slabs

Local uniform convergence of the transported functions and an upper
bound for one extra derivative give local uniform convergence of every
ordered derivative in the stated range. The estimate is on the plane.
It does not require a uniform modulus in physical time.
-/

noncomputable section
open Set Filter
open scoped Topology ContDiff

namespace GsqgSingular.EarlyProfile
open GlobalEnergy (Word step axis jet SupBound)
open EarlyEnergy (pathJet pathStep)

variable {f : Field} {A h : ℝ}

theorem coordinate_difference (hf : ContDiff ℝ (2:ℕ) f) (i : Bool)
    (hb : ∀ x, |step 1 i (step 1 i f) x| ≤ A) (hA : 0 ≤ A) (hh : 0 < h) (x : Point) :
    h*|step 1 i f x| ≤ A*h*h + |f (x + h • axis i)| + |f x| := by
  have h₀ := left_mem_Icc.mpr hh.le
  have hd : Differentiable ℝ (step 1 i f) :=
    (EarlyEnergy.step_reg (n := 1) hf i).differentiable (by simp)
  have hD (r : ℝ) (hr : r ∈ Icc 0 h) :
      ‖step 1 i f (x + r • axis i) - step 1 i f x‖ ≤ A*h := by
    have hc := (convex_Icc (0:ℝ) h).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun t _ => (EarlyEnergy.path_along hd i x t).hasDerivWithinAt)
      (C := A) (fun t _ => by rw [Real.norm_eq_abs]; exact hb _) h₀ hr
    simp only [zero_smul, add_zero, sub_zero, Real.norm_eq_abs, abs_of_nonneg hr.1] at hc
    rw [Real.norm_eq_abs]
    exact hc.trans (mul_le_mul_of_nonneg_left hr.2 hA)
  obtain ⟨r,hr,he⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ => f (x+t • axis i))
    (fun t => step 1 i f (x+t • axis i)) hh
    (hf.continuous.comp (continuous_const.add (continuous_id.smul continuous_const))).continuousOn
    (fun t _ => EarlyEnergy.path_along (hf.differentiable (by simp)) i x t)
  simp only [zero_smul, add_zero, sub_zero] at he
  have hb' := hD r (Ioo_subset_Icc_self hr)
  rw [Real.norm_eq_abs,abs_sub_comm] at hb'
  have H := (sub_le_iff_le_add'.mp ((abs_sub_abs_le_abs_sub _ _).trans hb'))
  rw [he, abs_div, abs_of_pos hh] at H
  have ht := mul_le_mul_of_nonneg_right H hh.le
  rw [add_mul,div_mul_cancel₀ _ hh.ne'] at ht
  linarith [abs_sub (f (x+h • axis i)) (f x)]

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  {S : X → ℝ} {W : X → Path} {m : ℕ} {w : Word}

theorem LocallyUniform.step (hW : LocallyUniform S W) (hS : ∀ a, 0 ≤ S a)
    (hA : 0 ≤ A)
    (hc : ∀ a, ∀ s ∈ Icc 0 (S a), ContDiff ℝ (2:ℕ) (W a s))
    (hb : ∀ a, ∀ s ∈ Icc 0 (S a), SupBound 1 2 (W a s) A) (i : Bool) :
    LocallyUniform S (fun a => pathStep i (W a)) := by
  intro p K hK ε hε
  let h := ε/(8*(A+1))
  have hh : 0 < h := by unfold h; positivity
  have hh' : h*(8*(A+1)) = ε := div_mul_cancel₀ _ (by positivity)
  let L := (fun x : Point => x + h • axis i) '' K
  have hL : IsCompact L := hK.image (continuous_id.add continuous_const)
  filter_upwards [hW p _ (hK.union hL) (ε*h/8) (by positivity)] with q hq
  intro s hs x hx
  let f := W q (S q*s)
  let g := W p (S p*s)
  have hf : ContDiff ℝ (2:ℕ) f := hc q _ (unit_time (hS q) hs)
  have hg : ContDiff ℝ (2:ℕ) g := hc p _ (unit_time (hS p) hs)
  have hfg (y : Point) : |GlobalEnergy.step 1 i (GlobalEnergy.step 1 i (f-g)) y| ≤ 2*A := by
    change |jet 1 [i,i] (f-g) y| ≤ _
    rw [EarlyEnergy.jet_sub hf hg (by simp), Pi.sub_apply, two_mul]
    exact (abs_sub _ _).trans (add_le_add
      (hb q _ (unit_time (hS q) hs) _ (by simp) _)
      (hb p _ (unit_time (hS p) hs) _ (by simp) _))
  have h₀ : |(f-g) x| < ε*h/8 := hq _ hs _ (Or.inl hx)
  have h₁ : |(f-g) (x + h • axis i)| < ε*h/8 :=
    hq _ hs _ (Or.inr ⟨x,hx,rfl⟩)
  have hd := coordinate_difference (f := f-g) (hf.sub hg) i hfg (by positivity) hh x
  change |jet 1 [i] f x - jet 1 [i] g x| < ε
  rw [← Pi.sub_apply, ← EarlyEnergy.jet_sub hf hg (by simp)]
  change |GlobalEnergy.step 1 i (f-g) x| < ε
  apply lt_of_mul_lt_mul_left _ hh.le
  refine hd.trans_lt ?_
  have hm : h*(8*(A+1))*h = ε*h := congrArg (fun z : ℝ => z*h) hh'
  linarith only [h₀,h₁,hm,mul_pos hh hh,mul_pos hε hh]

/-- One uniform derivative beyond the output order suffices. -/
theorem LocallyUniform.ordered (hW : LocallyUniform S W) (hS : ∀ a, 0 ≤ S a)
    (hA : 0 ≤ A)
    (hc : ∀ a, ∀ s ∈ Icc 0 (S a), ContDiff ℝ (m+1:ℕ) (W a s))
    (hb : ∀ a, ∀ s ∈ Icc 0 (S a), SupBound 1 (m+1) (W a s) A)
    (hw : w.length ≤ m) :
    LocallyUniform S (fun a => pathJet w (W a)) := by
  induction w with
  | nil => exact hW
  | cons i w ih =>
    simp only [List.length_cons] at hw
    refine (ih (by omega)).step hS hA ?_ ?_ i
    · intro a s hs
      exact EarlyEnergy.jet_reg (m := 2) (w := w) (hc a s hs) (by omega)
    · intro a s hs v hv x
      change |jet 1 v (jet 1 w (W a s)) x| ≤ A
      rw [← GlobalEnergy.jet_append]
      exact hb a s hs _ (by rw [List.length_append]; omega) _

theorem LocallyUniform.ordered_physical (hW : LocallyUniform S W)
    (hS : ∀ a, 0 ≤ S a) (hSc : Continuous S) (hA : 0 ≤ A)
    (hc : ∀ a, Spatial (S a) (m+1) (W a))
    (hb : ∀ a, ∀ s ∈ Icc 0 (S a), SupBound 1 (m+1) (W a s) A)
    (hw : w.length ≤ m)
    {p : Y → X} {t : Y → ℝ} {x : Y → Point}
    (hp : Continuous p) (ht : Continuous t) (hx : Continuous x)
    (hi : ∀ y, t y ∈ Icc 0 (S (p y))) :
    Continuous (fun y => jet 1 w (W (p y) (t y)) (x y)) := by
  refine (hW.ordered hS hA (fun a => (hc a).1) hb hw).physical hSc ?_ hp ht hx hi
  intro a
  exact (EarlyEnergy.joint_jet (hc a) (w := w) (by omega)).comp_continuous
    (continuous_fst.subtypeVal.prodMk continuous_snd) (fun z => ⟨z.1.property,mem_univ _⟩)

end GsqgSingular.EarlyProfile


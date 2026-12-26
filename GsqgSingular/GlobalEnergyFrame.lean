/- Jianuo Xu, CC BY 4.0. -/
module

public import GsqgSingular.GlobalEnergyTransport

@[expose] public section

/-!
# Derivative transfer to the local rotating frame

Only the physical field is assumed periodic. Its pullback by a rotation
and dilation need not have the original lattice of periods. The
chain rule is applied one direction at a time in the physical field.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Real ContDiff Topology
namespace GsqgSingular.GlobalEnergy

variable {δ α D A : ℝ} {f g χ : Field} {n : ℕ} {O : Cut.Rotation} {w : Word}

theorem FinReg.smul_jet (hf : FinReg n f) (a δ : ℝ) (hw : w.length ≤ n) :
    jet δ w (a • f) = a • jet δ w f := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    simp only [List.length_cons] at hw
    rw [jet, ih (by omega), jet]
    funext x
    unfold step
    rw [fderiv_const_smul (hf.jet_diff (w := w) δ (by omega) x)]
    rfl

def frame (δ : ℝ) (O : Cut.Rotation) (f : Field) : Field :=
  f ∘ ((δ • O) : Cut.Rotation)

def direction (δ : ℝ) (v : Point) (f : Field) : Field :=
  v.1 • step δ false f + v.2 • step δ true f

theorem direction_reg (hf : FinReg (n+1) f) (δ : ℝ) (v : Point) :
    FinReg n (direction δ v f) :=
  ((hf.step_reg δ false).smul v.1).add ((hf.step_reg δ true).smul v.2)

theorem direction_bound (hf : FinReg (n+1) f) (hb : SupBound δ (n+1) f A)
    {v : Point} (hv : ‖v‖ ≤ 1) : SupBound δ n (direction δ v f) (2*A) := by
  intro u hu x
  have h₁ := hf.step_reg δ false
  have h₂ := hf.step_reg δ true
  rw [direction, (h₁.smul v.1).add_jet (h₂.smul v.2) δ hu, h₁.smul_jet _ δ hu,
    h₂.smul_jet _ δ hu, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul,
    smul_eq_mul, two_mul]
  have h (i : Bool) : |jet δ u (step δ i f) x| ≤ A := by
    rw [← jet_snoc]
    exact hb _ (by simpa using hu) x
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_mul, ← Real.norm_eq_abs v.1, ← Real.norm_eq_abs v.2]
  exact add_le_add
    ((mul_le_of_le_one_left (abs_nonneg _) ((norm_fst_le v).trans hv)).trans (h false))
    ((mul_le_of_le_one_left (abs_nonneg _) ((norm_snd_le v).trans hv)).trans (h true))

theorem step_frame (hf : FinReg (n+1) f) (δ : ℝ) (O : Cut.Rotation) (i : Bool) :
    step 1 i (frame δ O f) = frame δ O (direction δ (O (axis i)) f) := by
  let T : Cut.Rotation := δ • O
  funext x
  change fderiv ℝ (f ∘ T) x ((1 : ℝ) • axis i) = _
  rw [one_smul, fderiv_comp x (hf.diff (by omega) _) T.differentiableAt, T.fderiv,
    ContinuousLinearMap.comp_apply]
  change fderiv ℝ f (T x) (δ • O (axis i)) =
    (O (axis i)).1 * step δ false f (T x) + (O (axis i)).2 * step δ true f (T x)
  rw [map_smul, smul_eq_mul, EnergyUnique.gradient_components (fderiv ℝ f (T x)),
    step_apply, step_apply]
  simp only [axis]
  ring

theorem frame_bound (hf : FinReg n f) (hb : SupBound δ n f A)
    (hO : ∀ z, PV.radius (O z) = PV.radius z) (hw : w.length ≤ n) (x : Point) :
    |jet 1 w (frame δ O f) x| ≤ 2 ^ w.length * A := by
  induction w using List.reverseRecOn generalizing n f A with
  | nil =>
    rw [List.length_nil, pow_zero, one_mul]
    exact hb [] (Nat.zero_le n) (δ • O x)
  | append_singleton w i ih =>
    cases n with
    | zero => simp at hw
    | succ n =>
      have hv : ‖O (axis i)‖ ≤ 1 := by
        refine (PV.norm_le_radius _).trans ?_
        rw [hO]
        cases i <;> simp [PV.radius, PV.sqLen, axis]
      rw [jet_snoc, step_frame hf, List.length_append, List.length_singleton, pow_succ, mul_assoc]
      exact ih (direction_reg hf _ _) (direction_bound hf hb hv) (by simpa using hw)

theorem jet_local {x : Point} (h : f =ᶠ[𝓝 x] g) (δ : ℝ) (w : Word) :
    jet δ w f x = jet δ w g x := by
  induction w generalizing x with
  | nil => exact h.eq_of_nhds
  | cons i w ih =>
    have he : jet δ w f =ᶠ[𝓝 x] jet δ w g :=
      h.eventuallyEq_nhds.mono fun _ h' => ih h'
    rw [jet, jet, step, step, he.fderiv_eq]


/-- A local comparison can use a profile W defined on the plane,
provided it agrees with the global comparison near the evaluation
point in the moving coordinates. -/
theorem frame_error (hf : SmoothPeriodic f) (hg : FinReg 6 g)
    (hδ : 0 < δ) (h₁ : δ ≤ 1) (hO : ∀ z, PV.radius (O z) = PV.radius z)
    {x : Point} {W : Field} (hl : frame δ O g =ᶠ[𝓝 x] W) (hw : w.length ≤ 4) :
    |jet 1 w (frame δ O f - W) x| ≤ 256 * size δ (f-g) := by
  have he := (FinReg.of_smooth hf 6).sub hg
  have hb := embedding_finite_reg he hδ h₁
  have hj : frame δ O f - W =ᶠ[𝓝 x] frame δ O (f-g) := by
    filter_upwards [hl] with y hy
    exact congrArg (frame δ O f y - ·) hy.symm
  rw [jet_local hj]
  have h₂ : (2:ℝ) ^ w.length ≤ 16 :=
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hw).trans_eq (by norm_num)
  exact (frame_bound (he.mono (by decide : 4 ≤ 6)) hb hO hw x).trans
    ((mul_le_mul_of_nonneg_right h₂ (mul_nonneg (by norm_num) (size_nonneg _ _))).trans_eq
      (by ring))

/-- The actual localized correction is estimated at the energy
width even when the cutoff width is unrelated to it. -/
theorem cutoff_error (hα : 1 < α) (hu : α < 2) (hχ : Cut.Valid D χ)
    (hf : FinReg 6 f) (hδ : 0 < δ) (h₁ : δ ≤ 1) (i : Bool) (x : Point) :
    |Cut.law α δ χ i f x| ≤ Cut.constant α D * (16 * size δ f) := by
  have hm := Mollifier.approx hf
  have h := Cut.approx_law hα hu hχ (hm.mono (by decide : 1 ≤ 6)) i
  have ht := (h.uniform.2.tendsto_at x).const_mul (δ ^ (α-1))
  have he (f : Field) : δ ^ (α-1) * Cut.law α 1 χ i f x = Cut.law α δ χ i f x :=
    (Cut.law_scale α δ χ f i x).symm
  simp_rw [he] at ht
  refine le_of_tendsto_of_tendsto ht.abs
    (((hm.size_limit δ).const_mul 16).const_mul (Cut.constant α D)) ?_
  filter_upwards with l
  have hr := hm.uniform.1 l
  have hb := embedding hr hδ h₁
  exact (Cut.operator hα hu hδ hχ i).bounded hr
    (mul_nonneg (by norm_num) (size_nonneg _ _)) (hb [] (by decide))
    (fun j => hb [j] (by simp)) x

end GsqgSingular.GlobalEnergy

/- Jianuo Xu, CC BY 4.0. -/
module

public import GsqgSingular.LocalComparison

@[expose] public section

/-!
# Global comparison at a moving physical width

The two letters denote coordinate directions. A word of length m acts
by a composition of m derivatives scaled by δ. Canonical words select each
mixed partial exactly once in the sum of squares.
The area correction for the rescaled torus is δ⁻².
-/

noncomputable section
open MeasureTheory Set
open scoped ContDiff Real
namespace GsqgSingular.GlobalEnergy
open LocalComparison

abbrev Word := List Bool

def axis : Bool → Point
  | false => (1,0)
  | true => (0,1)

def step (δ : ℝ) (i : Bool) (f : Field) : Field := fun x =>
  fderiv ℝ f x (δ • axis i)

def jet (δ : ℝ) : Word → Field → Field
  | [], f => f
  | i :: w, f => step δ i (jet δ w f)

def words : ℕ → Finset Word
  | 0 => {[]}
  | n + 1 => insert [] (((words n).image (List.cons false)) ∪
      ((words n).image (List.cons true)))

/-- A canonical word records first the horizontal and then the
vertical multiplicity of a multi-index. -/
def canonical : Word → Word
  | [] => []
  | false :: w => false :: canonical w
  | true :: w => canonical w ++ [true]

/-- Each mixed partial is counted once, with no multinomial factor. -/
def indices (n : ℕ) : Finset Word := (words n).image canonical

def l2 (f : Field) : ℝ := √(mass f)

def pair (f g : Field) : ℝ := ∫ x in cell, f x * g x

def energy (δ : ℝ) (f : Field) : ℝ :=
  (∑ w ∈ indices 6, mass (jet δ w f)) / δ ^ 2

def size (δ : ℝ) (f : Field) : ℝ := √(energy δ f)

/-- All coordinate derivatives through n, on the whole lift. -/
def SupBound (δ : ℝ) (n : ℕ) (f : Field) (A : ℝ) : Prop :=
  ∀ w : Word, w.length ≤ n → ∀ x, |jet δ w f x| ≤ A

/-- Only the derivatives of positive order are needed, and only on
the closed support of the error. The velocity component v is already
divided by δ. -/
def Margin (δ : ℝ) (v e : Field) (H : ℝ) : Prop :=
  ∀ w : Word, w ≠ [] → w.length ≤ 6 → ∀ x ∈ tsupport e, |jet δ w v x| ≤ H

/-- Scalar component of a scaled operator. The three estimates concern
one scalar at a time and neither the transport equation nor H⁶. -/
structure Operator (δ C : ℝ) (D : Field → Field) : Prop where
  reg : ∀ {f}, SmoothPeriodic f → SmoothPeriodic (D f)
  commute : ∀ {f}, SmoothPeriodic f → ∀ i, step δ i (D f) = D (step δ i f)
  bounded : ∀ {f A}, SmoothPeriodic f → 0 ≤ A → (∀ x, |f x| ≤ A) →
    (∀ i x, |step δ i f x| ≤ A) → ∀ x, |D f x| ≤ C * A
  square : ∀ {f A}, SmoothPeriodic f → 0 ≤ A → l2 f ≤ A →
    (∀ i, l2 (step δ i f) ≤ A) → l2 (D f) ≤ C * A
  diagonal : ∀ {f a A}, SmoothPeriodic f → SmoothPeriodic a → 0 ≤ A →
    (∀ x, |a x| ≤ A) → (∀ i x, |step δ i a x| ≤ A) →
    |pair f (D f * a)| ≤ C * A * mass f

variable {δ C : ℝ} {f g : Field} {w : Word} {n : ℕ}


theorem add_reg (hf : SmoothPeriodic f) (hg : SmoothPeriodic g) : SmoothPeriodic (f + g) :=
  ⟨hf.1.add hg.1, fun x k => congrArg₂ (· + ·) (hf.2 x k) (hg.2 x k)⟩

theorem sub_reg (hf : SmoothPeriodic f) (hg : SmoothPeriodic g) : SmoothPeriodic (f - g) :=
  ⟨hf.1.sub hg.1, fun x k => congrArg₂ (· - ·) (hf.2 x k) (hg.2 x k)⟩

theorem mul_reg (hf : SmoothPeriodic f) (hg : SmoothPeriodic g) : SmoothPeriodic (f * g) :=
  ⟨hf.1.mul hg.1, fun x k => congrArg₂ (· * ·) (hf.2 x k) (hg.2 x k)⟩

theorem smul_reg (hf : SmoothPeriodic f) (a : ℝ) : SmoothPeriodic (a • f) :=
  ⟨contDiff_const.mul hf.1, fun x k => congrArg (a * ·) (hf.2 x k)⟩

theorem step_apply (δ : ℝ) (i : Bool) (f : Field) (x : Point) :
    step δ i f x = δ * fderiv ℝ f x (axis i) := by
  rw [step, map_smul, smul_eq_mul]

theorem step_reg (hf : SmoothPeriodic f) (δ : ℝ) (i : Bool) :
    SmoothPeriodic (step δ i f) := Decay.smooth_periodic_deriv hf _

theorem jet_reg (hf : SmoothPeriodic f) (δ : ℝ) (w : Word) :
    SmoothPeriodic (jet δ w f) := by
  induction w with
  | nil => exact hf
  | cons i w ih => exact step_reg ih δ i

theorem step_mul (hf : SmoothPeriodic f) (hg : SmoothPeriodic g) (δ : ℝ) (i : Bool) :
    step δ i (f * g) = step δ i f * g + f * step δ i g := by
  funext x
  unfold step
  rw [fderiv_mul (hf.1.differentiable (by simp) x) (hg.1.differentiable (by simp) x)]
  change f x * fderiv ℝ g x _ + g x * fderiv ℝ f x _ =
    fderiv ℝ f x _ * g x + f x * fderiv ℝ g x _
  ring

theorem jet_add (hf : SmoothPeriodic f) (hg : SmoothPeriodic g) (δ : ℝ) (w : Word) :
    jet δ w (f + g) = jet δ w f + jet δ w g := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    rw [jet, ih, jet, jet]
    funext x
    unfold step
    rw [fderiv_add ((jet_reg hf δ w).1.differentiable (by simp) x)
      ((jet_reg hg δ w).1.differentiable (by simp) x)]
    rfl

theorem jet_sub (hf : SmoothPeriodic f) (hg : SmoothPeriodic g) (δ : ℝ) (w : Word) :
    jet δ w (f - g) = jet δ w f - jet δ w g := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    rw [jet, ih, jet, jet]
    funext x
    unfold step
    rw [fderiv_sub ((jet_reg hf δ w).1.differentiable (by simp) x)
      ((jet_reg hg δ w).1.differentiable (by simp) x)]
    rfl

theorem step_smul (hf : SmoothPeriodic f) (δ a : ℝ) (i : Bool) :
    step δ i (a • f) = a • step δ i f := by
  funext x
  unfold step
  rw [fderiv_const_smul (hf.1.differentiable (by simp) x)]
  rfl

theorem jet_smul (hf : SmoothPeriodic f) (δ a : ℝ) (w : Word) :
    jet δ w (a • f) = a • jet δ w f := by
  induction w with
  | nil => rfl
  | cons i w ih => rw [jet, ih, jet, step_smul (jet_reg hf δ w)]

theorem jet_scale (hf : SmoothPeriodic f) (δ : ℝ) (w : Word) :
    jet δ w f = (δ ^ w.length) • jet 1 w f := by
  induction w with
  | nil => simp [jet]
  | cons i w ih =>
    rw [jet, ih, jet, step_smul (jet_reg hf 1 w)]
    funext x
    simp only [Pi.smul_apply, smul_eq_mul, step_apply, List.length_cons, pow_succ]
    ring

theorem jet_append (δ : ℝ) (w v : Word) (f : Field) :
    jet δ (w ++ v) f = jet δ w (jet δ v f) := by
  induction w with
  | nil => rfl
  | cons i w ih => simp only [List.cons_append, jet, ih]

theorem jet_snoc (δ : ℝ) (w : Word) (i : Bool) (f : Field) :
    jet δ (w ++ [i]) f = jet δ w (step δ i f) := jet_append _ _ _ _

theorem jet_support (δ : ℝ) (w : Word) (f : Field) :
    tsupport (jet δ w f) ⊆ tsupport f := by
  induction w with
  | nil => exact Subset.rfl
  | cons i w ih => exact (tsupport_fderiv_apply_subset ℝ (δ • axis i)).trans ih

theorem jet_supported {x : Point} (hx : jet δ w f x ≠ 0) : x ∈ tsupport f :=
  jet_support δ w f (subset_closure hx)

theorem mem_words : w ∈ words n ↔ w.length ≤ n := by
  induction n generalizing w with
  | zero => simp [words]
  | succ n ih =>
    cases w with
    | nil => simp [words]
    | cons i w => cases i <;> simp [words, ih]


theorem step_comm (hf : SmoothPeriodic f) (δ : ℝ) (i j : Bool) :
    step δ i (step δ j f) = step δ j (step δ i f) := by
  have h₁ := step_reg hf δ i
  have h₂ := step_reg hf δ j
  have h₃ := step_reg h₂ δ i
  have h₄ := step_reg h₁ δ j
  apply FourierUnique.fourier_injective h₃.1.continuous h₄.1.continuous h₃.2 h₄.2
  intro k
  rw [show fourier (step δ i (step δ j f)) k = _ from
      Parseval.directional (h₂.1.of_le (by simp)) h₂.2 _ k,
    show fourier (step δ j (step δ i f)) k = _ from
      Parseval.directional (h₁.1.of_le (by simp)) h₁.2 _ k]
  unfold step
  rw [Parseval.directional (hf.1.of_le (by simp)) hf.2,
    Parseval.directional (hf.1.of_le (by simp)) hf.2]
  ring

theorem jet_comm (hf : SmoothPeriodic f) (δ : ℝ) (w : Word) (i : Bool) :
    jet δ w (step δ i f) = step δ i (jet δ w f) := by
  induction w with
  | nil => rfl
  | cons j w ih => rw [jet, ih, jet, step_comm (jet_reg hf δ w)]

theorem canonical_length (w : Word) : (canonical w).length = w.length := by
  induction w with
  | nil => rfl
  | cons i w ih => cases i <;> simp [canonical, ih]

theorem indices_length (h : w ∈ indices n) : w.length ≤ n := by
  obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp h
  rw [canonical_length]
  exact mem_words.mp hv

theorem canonical_counts (w : Word) :
    ∃ i j : ℕ, w.length = i+j ∧
      canonical w = List.replicate i false ++ List.replicate j true := by
  induction w with
  | nil => exact ⟨0,0,rfl,rfl⟩
  | cons b w ih =>
    obtain ⟨i,j,hl,he⟩ := ih
    cases b
    · exact ⟨i+1,j, by simp only [List.length_cons,hl]; omega,
        by rw [canonical,he,List.replicate_succ,List.cons_append]⟩
    · exact ⟨i,j+1, by simp only [List.length_cons,hl]; omega,
        by rw [canonical,he,List.replicate_add,List.append_assoc]; rfl⟩

theorem canonical_replicate (i j : ℕ) :
    canonical (List.replicate i false ++ List.replicate j true) =
      List.replicate i false ++ List.replicate j true := by
  induction i with
  | zero =>
    simp only [List.replicate_zero,List.nil_append]
    induction j with
    | zero => rfl
    | succ j ih =>
      conv => lhs; rw [List.replicate_succ,canonical,ih]
      rw [List.replicate_add]
      rfl
  | succ i ih => rw [List.replicate_succ,List.cons_append,canonical,ih]

theorem mem_indices : w ∈ indices n ↔ ∃ i j : ℕ, i+j ≤ n ∧
    w = List.replicate i false ++ List.replicate j true := by
  constructor
  · intro h
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨i,j,hl,he⟩ := canonical_counts v
    exact ⟨i,j,hl ▸ mem_words.mp hv, he⟩
  · rintro ⟨i,j,hij,rfl⟩
    exact Finset.mem_image.mpr ⟨_, mem_words.mpr (by simpa using hij), canonical_replicate i j⟩

theorem jet_canonical (hf : SmoothPeriodic f) (δ : ℝ) (w : Word) :
    jet δ (canonical w) f = jet δ w f := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    cases i
    · rw [canonical,jet,jet,ih]
    · rw [canonical,jet_snoc,jet_comm hf,ih,jet]

theorem Operator.jet_eq {D : Field → Field} (h : Operator δ C D)
    (hf : SmoothPeriodic f) (w : Word) : jet δ w (D f) = D (jet δ w f) := by
  induction w with
  | nil => rfl
  | cons i w ih => rw [jet, ih, jet, h.commute (jet_reg hf δ w)]

theorem l2_nonneg (f : Field) : 0 ≤ l2 f := Real.sqrt_nonneg _

theorem l2_sq (f : Field) : l2 f ^ 2 = mass f := Real.sq_sqrt (mass_nonneg _)

theorem energy_nonneg (δ : ℝ) (f : Field) : 0 ≤ energy δ f :=
  div_nonneg (Finset.sum_nonneg fun _ _ => mass_nonneg _) (sq_nonneg _)

theorem size_nonneg (δ : ℝ) (f : Field) : 0 ≤ size δ f := Real.sqrt_nonneg _

theorem size_sq (δ : ℝ) (f : Field) : size δ f ^ 2 = energy δ f :=
  Real.sq_sqrt (energy_nonneg _ _)

theorem raw_sum (hδ : 0 < δ) (f : Field) :
    (∑ w ∈ indices 6, mass (jet δ w f)) = (δ * size δ f) ^ 2 := by
  rw [mul_pow, size_sq, energy]
  field_simp

theorem l2_jet_le (hδ : 0 < δ) (hf : SmoothPeriodic f) (hw : w.length ≤ 6) :
    l2 (jet δ w f) ≤ δ * size δ f := by
  apply Real.sqrt_le_iff.mpr
  refine ⟨mul_nonneg hδ.le (size_nonneg _ _), ?_⟩
  rw [← raw_sum hδ, ← jet_canonical hf δ w]
  exact Finset.single_le_sum (f := fun v => mass (jet δ v f))
    (fun _ _ => mass_nonneg _) (Finset.mem_image.mpr ⟨w,mem_words.mpr hw,rfl⟩)

theorem pair_le (hf : SmoothPeriodic f) (hg : SmoothPeriodic g) :
    |pair f g| ≤ l2 f * l2 g := integral_product hf.1.continuous hg.1.continuous

theorem pair_add {a : Field} (ha : SmoothPeriodic a) (hf : SmoothPeriodic f)
    (hg : SmoothPeriodic g) : pair a (f + g) = pair a f + pair a g := by
  simp only [pair, Pi.add_apply, mul_add]
  exact integral_add ((ha.1.continuous.mul hf.1.continuous).continuousOn.integrableOn_compact
    Gradient.cell_compact) ((ha.1.continuous.mul hg.1.continuous).continuousOn.integrableOn_compact
      Gradient.cell_compact)

theorem pair_sub {a : Field} (ha : SmoothPeriodic a) (hf : SmoothPeriodic f)
    (hg : SmoothPeriodic g) : pair a (f - g) = pair a f - pair a g := by
  simp only [pair, Pi.sub_apply, mul_sub]
  exact integral_sub ((ha.1.continuous.mul hf.1.continuous).continuousOn.integrableOn_compact
    Gradient.cell_compact) ((ha.1.continuous.mul hg.1.continuous).continuousOn.integrableOn_compact
      Gradient.cell_compact)

theorem pair_smul (a : ℝ) (f g : Field) : pair f (a • g) = a * pair f g := by
  simp only [pair, Pi.smul_apply, smul_eq_mul, mul_left_comm _ a, integral_const_mul]

end GsqgSingular.GlobalEnergy

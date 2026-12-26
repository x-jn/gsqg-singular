/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.BareTangentPotential

@[expose] public section

/-!
# Self-interaction in the actual anisotropic test seminorm

The cutoff radius is a physical length. No relation beyond δh ≤ r
is needed since the two masks are subtracted as whole functions.
-/

noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace GsqgSingular.BareTangent

open PV (radius norm_le_radius)
open PV.Convolution (squareVelocity square_odd)

def interaction (α δ r : ℝ) (O : Point →L[ℝ] Point) (f g : Field) : Field :=
  bracket δ (potential α δ r O f) g

def price (α h B A : ℝ) (m : ℕ) := cost α h B (potentialConstant α) A m

variable {α C δ h R A M N B r ε η : ℝ} {O : Point →L[ℝ] Point} {f g : Field}
variable {n m : ℕ} {S E : Set Point} {V : Point → Set Point} {ξ : Point → CoVec}

theorem price_nonneg (hb : α < 2) (hh : 0 < h) (hB : 0 ≤ B) (A : ℝ) (m : ℕ) :
    0 ≤ price α h B A m :=
  cost_nonneg _ hh hB (potentialConstant_pos hb).le _ _

theorem price_mono (hb : α < 2) (hh : 0 < h) (hB : 0 ≤ B) (A : ℝ) (hn : n ≤ m) :
    price α h B A n ≤ price α h B A m := by
  unfold price cost
  have := potentialConstant_pos hb
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (Nat.cast_le.mpr hn) _) (by positivity)

/-- Exact conversion to the physical transport term. -/
theorem interaction_eq (ha : 1 < α) (hb : α < 2) (hδ : 0 < δ) (hr : 0 < r)
    (hO : ∀ z, radius (O z) = radius z) (hf : SmoothPeriodic f) (g : Field) (x : Point) :
    interaction α δ r O f g x = δ^α * fderiv ℝ g x (squareVelocity α r O f x) := by
  rw [interaction, bracket_eq, potential_velocity δ ha hb hr hO hf, map_smul,
    smul_eq_mul, ← mul_assoc, ← Real.rpow_natCast, ← Real.rpow_add hδ,
    show ((2:ℕ):ℝ)+(α-2) = α by push_cast; ring]

theorem physical_interaction (ha : 1 < α) (hb : α < 2) (hδ : 0 < δ) (hr : 0 < r)
    (hO : ∀ z, radius (O z) = radius z) (hf : SmoothPeriodic f) (g : Field)
    (x : Point) (a : ℝ) :
    fderiv ℝ g x (a • squareVelocity α r O f x) =
      (a / δ^α) * interaction α δ r O f g x := by
  rw [interaction_eq ha hb hδ hr hO hf, map_smul, smul_eq_mul,
    ← mul_assoc, div_mul_cancel₀ _ (Real.rpow_pos_of_pos hδ _).ne']

theorem interaction_regular (δ : ℝ) (hb : α < 2) (hr : 0 < r)
    (hO : ∀ z, radius (O z) = radius z) (hf : SmoothPeriodic f) (hg : SmoothPeriodic g) :
    SmoothPeriodic (interaction α δ r O f g) :=
  bracket_regular δ (potential_regular δ hb hr hO hf) hg

theorem interaction_zero_on_const {z : Point} {a : ℝ}
    (α δ r : ℝ) (O : Point →L[ℝ] Point) (f : Field)
    (hg : g =ᶠ[𝓝 z] (fun _ => a)) : interaction α δ r O f g z = 0 :=
  bracket_zero_on_const _ _ hg

theorem tsupport_interaction (α δ r : ℝ) (O : Point →L[ℝ] Point) (f g : Field) :
    tsupport (interaction α δ r O f g) ⊆ tsupport g := tsupport_bracket _ _ _

theorem even_jet (hg : SmoothPeriodic g) (he : ∀ y, g (-y) = g y) (x u : Point) :
    fderiv ℝ g (-x) (-u) = fderiv ℝ g x u := by
  have hneg : HasFDerivAt (fun y : Point => -y) (-(ContinuousLinearMap.id ℝ Point)) x :=
    (hasFDerivAt_id (𝕜 := ℝ) x).neg
  have ht := ((hg.1.differentiable (by simp) (-x)).hasFDerivAt.comp x hneg).fderiv
  rw [show g ∘ (fun y : Point => -y) = g from funext he] at ht
  rw [ht]
  rfl

theorem interaction_even (ha : 1 < α) (hb : α < 2) (hδ : 0 < δ) (hr : 0 < r)
    (hO : ∀ z, radius (O z) = radius z) (hf : SmoothPeriodic f) (hg : SmoothPeriodic g)
    (hef : ∀ y, f (-y) = f y) (heg : ∀ y, g (-y) = g y) (x : Point) :
    interaction α δ r O f g (-x) = interaction α δ r O f g x := by
  rw [interaction_eq ha hb hδ hr hO hf, interaction_eq ha hb hδ hr hO hf,
    square_odd ha hb hr hO hef, even_jet hg heg]

theorem interaction_bound (ha : 1 < α) (hb : α < 2) (hδ : 0 < δ) (hh : 0 < h)
    (hR : 0 ≤ R) (hC : 0 < C) (hM : 0 ≤ M) (hN : 0 ≤ N) (hA : C*R ≤ A)
    (hr : δ*h ≤ r) (hB : 0 ≤ B) (hm : 1 ≤ m)
    (hO : ∀ z, radius (O z) = radius z) (hf : SmoothPeriodic f) (hg : SmoothPeriodic g)
    (hs : tsupport f ⊆ S) (he : ExteriorEstimate α C)
    (hv : ∀ z ∈ S, ∀ u ∈ V z, ‖u‖ ≤ h*R*δ)
    (hε : 0 ≤ ε) (ht : (1+ε)^m ≤ 2) (hp : Parallel S V (δ*h) ε)
    (hframe : HasFrame S V δ h B) (hF : Bound S V A m f M) (hG : Bound S V A m g N) :
    Bound S V A (m-1) (interaction α δ r O f g) (price α h B A m * M * N) :=
  bracket_bound hh hB (potentialConstant_pos hb).le ((mul_nonneg hC.le hR).trans hA)
    hM hN hm hframe (potential_regular δ hb ((mul_pos hδ hh).trans_le hr) hO hf).1 hg.1
    (potential_bound ha hb hδ hh hR hC hM hA hr hO hf hs he hv hε ht hp hF) hG

theorem interaction_size (ha : 1 < α) (hb : α < 2) (hδ : 0 < δ) (hh : 0 < h)
    (hR : 0 ≤ R) (hC : 0 < C) (hA₀ : 0 < A) (hA : C*R ≤ A)
    (hr : δ*h ≤ r) (hB : 0 ≤ B) (hm : 1 ≤ m)
    (hO : ∀ z, radius (O z) = radius z) (hf : SmoothPeriodic f) (hg : SmoothPeriodic g)
    (hs : tsupport f ⊆ S) (he : ExteriorEstimate α C)
    (hv : ∀ z ∈ S, ∀ u ∈ V z, ‖u‖ ≤ h*R*δ)
    (hε : 0 ≤ ε) (ht : (1+ε)^m ≤ 2) (hp : Parallel S V (δ*h) ε)
    (hframe : HasFrame S V δ h B) :
    size S V A (m-1) (interaction α δ r O f g) ≤
      price α h B A m * size S V A m f * size S V A m g := by
  obtain ⟨hM,hF⟩ := size_spec hf hA₀ (by positivity) hv m
  obtain ⟨hN,hG⟩ := size_spec hg hA₀ (by positivity) hv m
  exact (interaction_bound ha hb hδ hh hR hC hM hN hA hr hB hm hO hf hg hs he hv hε ht hp
    hframe hF hG).size_le (mul_nonneg (mul_nonneg (price_nonneg hb hh hB _ _) hM) hN)

/-- The concrete tangent tests generated by the transported covector.
The threshold C depends only on α. Neither the base set nor the
direction sets have to be measurable. -/
theorem tangent_estimate (ha : 1 < α) (hb : α < 2) :
    ∃ C : ℝ, 0 < C ∧
    ∀ {A δ h R r B ε η : ℝ} {O : Point →L[ℝ] Point} {m : ℕ}
      {S E : Set Point} {ξ : Point → CoVec} {f g : Field},
      0 < δ → 1 ≤ h → 0 < R → C*R ≤ A → δ*h ≤ r → 0 ≤ B → 1 ≤ m →
      (∀ z, radius (O z) = radius z) → SmoothPeriodic f → SmoothPeriodic g →
      tsupport f ⊆ S → 0 ≤ ε → (1+ε)^m ≤ 2 → 0 ≤ η → η * (h * R) ≤ ε →
      (∀ v, radius v ≤ δ → v ∈ E) → (∀ v ∈ E, radius v ≤ R * δ) →
      (∀ c : ℝ, 0 ≤ c → c ≤ 1 → ∀ v ∈ E, c • v ∈ E) →
      (∀ z ∈ S, δ * radius (dual (ξ z)) ≤ B) →
      (∀ z ∈ S, ∀ y, radius y ≤ 2*(δ*h) → z-y ∈ S →
        δ * radius (dual (ξ (z-y) - ξ z)) ≤ η) →
      size S (test E h ξ) A (m-1) (interaction α δ r O f g) ≤
        6 * (1+B) * potentialConstant α * h^(1-α) * A^2 * (m:ℝ)^8 *
          size S (test E h ξ) A m f * size S (test E h ξ) A m g := by
  obtain ⟨C,hC,he⟩ := exterior_estimate ha hb
  refine ⟨C,hC,?_⟩
  intro A δ h R r B ε η O m S E ξ f g hδ hh hR hA hr hB hm hO hf hg hs hε ht
    hη hsmall hin hout hbal hξ hdiff
  have hh' := zero_lt_one.trans_le hh
  exact interaction_size ha hb hδ hh' hR.le hC ((mul_pos hC hR).trans_le hA) hA hr hB hm
    hO hf hg hs he (fun _ _ u hu => (norm_le_radius u).trans (test_outer hh' hout hu))
    hε ht (fun z hz y hy hw _ hmem =>
      test_parallel hh' hδ hη hε hsmall hbal hout (hdiff z hz y hy hw) hmem)
    (test_frame hh hδ hB hin hξ)

end GsqgSingular.BareTangent

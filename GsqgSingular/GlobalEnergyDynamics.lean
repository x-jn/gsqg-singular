/- Jianuo Xu, CC BY 4.0. -/
module

public import GsqgSingular.GlobalEnergyTerms

@[expose] public section

/-!
# Spatial estimate for the global residual equation

All derivatives and pairings are in physical space. V is the total
transport velocity divided by the width. The true drift in the
integration by parts is therefore physical δ V. The parameter ν
is the common coefficient after scaling both singular operators.
-/

noncomputable section
open MeasureTheory Set
open scoped ContDiff Real
namespace GsqgSingular.GlobalEnergy
open LocalComparison

abbrev Components := Bool → Field
abbrev Family := Bool → Field → Field

def physical (δ : ℝ) (v : Components) (x : Point) : Point :=
  (δ * v false x, δ * v true x)

def velocity (ν : ℝ) (U : Family) (v : Components) (e G : Field) : Components :=
  fun i => v i + ν • (U i e + U i G)

def term (δ ν : ℝ) (K : Family) (V : Components) (e G : Field) (i : Bool) : Field :=
  V i * step δ i e + ν • (K i e * step δ i G)

/-- The differentiated quantity p is the time derivative of e, and
r is the physical residual of the model. -/
def ErrorEquation (δ ν : ℝ) (K : Family) (V : Components) (e G p r : Field) : Prop :=
  p + r = (-1 : ℝ) • (term δ ν K V e G false + term δ ν K V e G true)

variable {δ ν C A B H : ℝ} {e G p r v₁ v₂ : Field} {v V : Components}
    {U K : Family} {w : Word}

theorem physical_action (δ : ℝ) (V : Components) (e : Field) (x : Point) :
    fderiv ℝ e x (physical δ V x) =
      (V false * step δ false e + V true * step δ true e) x := by
  rw [EnergyUnique.gradient_components]
  simp only [physical, step_apply, axis, Pi.add_apply, Pi.mul_apply]
  ring

theorem velocity_reg (hU : ∀ i, Operator δ C (U i))
    (he : SmoothPeriodic e) (hG : SmoothPeriodic G) (hv : ∀ i, SmoothPeriodic (v i))
    (ν : ℝ) (i : Bool) : SmoothPeriodic (velocity ν U v e G i) :=
  add_reg (hv i) (smul_reg (add_reg ((hU i).reg he) ((hU i).reg hG)) _)

theorem term_reg (hK : ∀ i, Operator δ C (K i)) (he : SmoothPeriodic e)
    (hG : SmoothPeriodic G) (hV : ∀ i, SmoothPeriodic (V i)) (ν : ℝ) (i : Bool) :
    SmoothPeriodic (term δ ν K V e G i) :=
  add_reg (mul_reg (hV i) (step_reg he _ _)) (smul_reg
    (mul_reg ((hK i).reg he) (step_reg hG _ _)) _)

theorem comm_add (he : SmoothPeriodic e) (h₁ : SmoothPeriodic v₁)
    (h₂ : SmoothPeriodic v₂) (δ : ℝ) (w : Word) (i : Bool) :
    comm δ w i (v₁ + v₂) e = comm δ w i v₁ e + comm δ w i v₂ e := by
  have hx := jet_reg he δ w
  have hy := step_reg he δ i
  have hz := jet_reg hy δ w
  unfold comm
  rw [add_mul, add_mul, jet_add (mul_reg h₁ hy) (mul_reg h₂ hy),
    pair_add hx (jet_reg (mul_reg h₁ hy) _ _) (jet_reg (mul_reg h₂ hy) _ _),
    pair_add hx (mul_reg h₁ hz) (mul_reg h₂ hz)]
  ring

theorem comm_smul (he : SmoothPeriodic e) (hv : SmoothPeriodic v₁)
    (δ ν : ℝ) (w : Word) (i : Bool) :
    comm δ w i (ν • v₁) e = ν * comm δ w i v₁ e := by
  unfold comm
  rw [smul_mul_assoc, smul_mul_assoc, jet_smul (mul_reg hv (step_reg he _ _)),
    pair_smul, pair_smul, mul_sub]

theorem term_pair (hK : ∀ i, Operator δ C (K i))
    (he : SmoothPeriodic e) (hG : SmoothPeriodic G) (hV : ∀ i, SmoothPeriodic (V i))
    (ν : ℝ) (w : Word) (i : Bool) :
    pair (jet δ w e) (jet δ w (term δ ν K V e G i)) -
      pair (jet δ w e) (V i * jet δ w (step δ i e)) =
    comm δ w i (V i) e + ν * pair (jet δ w e) (jet δ w (K i e * step δ i G)) := by
  have ha := mul_reg (hV i) (step_reg he δ i)
  have hb := mul_reg ((hK i).reg he) (step_reg hG δ i)
  unfold term comm
  rw [jet_add ha (smul_reg hb ν), jet_smul hb, pair_add (jet_reg he _ _)
    (jet_reg ha _ _) (smul_reg (jet_reg hb _ _) ν), pair_smul]
  ring


theorem term_pair_le (hδ : 0 < δ) (hν : 0 ≤ ν) (hC : 0 ≤ C) (hH : 0 ≤ H)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hU : ∀ i, Operator δ C (U i))
    (hK : ∀ i, Operator δ C (K i)) (he : SmoothPeriodic e) (hG : SmoothPeriodic G)
    (hv : ∀ i, SmoothPeriodic (v i)) (hm : ∀ i, Margin δ (v i) e H)
    (ha : SupBound δ 4 e A) (hb : SupBound δ 7 G B)
    (hw : w.length ≤ 6) (i : Bool) :
    |pair (jet δ w e) (jet δ w (term δ ν K (velocity ν U v e G) e G i)) -
      pair (jet δ w e) (velocity ν U v e G i * jet δ w (step δ i e))| ≤
    64 * (H + ν * C * (A + 2 * B)) * (δ * size δ e) ^ 2 := by
  have hV := velocity_reg hU he hG hv ν
  rw [term_pair hK he hG hV]
  unfold velocity
  have hy := add_reg ((hU i).reg he) ((hU i).reg hG)
  rw [comm_add he (hv i) (smul_reg hy ν), comm_smul he hy,
    comm_add he ((hU i).reg he) ((hU i).reg hG)]
  have h₁ := exterior_comm hδ he (hv i) hH (hm i) hw i
  have h₂ := self_comm hδ hC hA (hU i) he ha hw i
  have h₃ := model_comm hδ hC hB (hU i) he hG hb hw i
  have h₄ := coupling_le hδ hC hB (hK i) he hG hb hw i
  have ht {x y X Y : ℝ} (hx : |x| ≤ X) (hy : |y| ≤ Y) :
      |x + y| ≤ X + Y := (abs_add_le _ _).trans (add_le_add hx hy)
  have hs {x X : ℝ} (hx : |x| ≤ X) : |ν * x| ≤ ν * X := by
    rw [abs_mul, abs_of_nonneg hν]
    exact mul_le_mul_of_nonneg_left hx hν
  apply (ht (ht h₁ (hs (ht h₂ h₃))) (hs h₄)).trans
  have hp : (2:ℝ) ^ w.length ≤ 64 :=
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hw).trans_eq (by norm_num)
  apply le_trans _ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hp
    (show 0 ≤ H + ν * C * (A + 2 * B) by positivity)) (sq_nonneg _))
  exact le_of_eq (by ring)

theorem transport_pair (he : SmoothPeriodic e) (hV : ∀ i, SmoothPeriodic (V i))
    (hd : FourierDeriv.divergence (physical δ V) = 0) (w : Word) :
    pair (jet δ w e) (V false * jet δ w (step δ false e)) +
      pair (jet δ w e) (V true * jet δ w (step δ true e)) = 0 := by
  have hx := jet_reg he δ w
  have hy := mul_reg (hV false) (step_reg hx δ false)
  have hz := mul_reg (hV true) (step_reg hx δ true)
  have hv : ContDiff ℝ 1 (physical δ V) :=
    (((smul_reg (hV false) δ).1.prodMk (smul_reg (hV true) δ).1).of_le (by simp))
  have hp : Periodic (physical δ V) := by
    intro x k
    simp only [physical, (hV false).2 x k, (hV true).2 x k]
  have h := EnergyUnique.transport_cancellation (hx.1.of_le (by simp)) hx.2 hv hp hd
  rw [jet_comm he, jet_comm he, ← pair_add hx hy hz]
  simp_rw [physical_action, mul_assoc (2 : ℝ)] at h
  rw [integral_const_mul] at h
  exact (mul_eq_zero.mp h).resolve_left two_ne_zero


/-- A bound for each component of the H⁶ energy sum. -/
theorem word_le (hδ : 0 < δ) (hν : 0 ≤ ν) (hC : 0 ≤ C) (hH : 0 ≤ H)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hU : ∀ i, Operator δ C (U i))
    (hK : ∀ i, Operator δ C (K i)) (he : SmoothPeriodic e) (hG : SmoothPeriodic G)
    (hp : SmoothPeriodic p) (hr : SmoothPeriodic r)
    (hv : ∀ i, SmoothPeriodic (v i)) (hm : ∀ i, Margin δ (v i) e H)
    (ha : SupBound δ 4 e A) (hb : SupBound δ 7 G B)
    (hd : FourierDeriv.divergence (physical δ (velocity ν U v e G)) = 0)
    (heq : ErrorEquation δ ν K (velocity ν U v e G) e G p r) (hw : w.length ≤ 6) :
    pair (jet δ w e) (jet δ w p) ≤
      128 * (H + ν * C * (A + 2 * B)) * (δ * size δ e) ^ 2 +
      l2 (jet δ w e) * l2 (jet δ w r) := by
  have hV := velocity_reg hU he hG hv ν
  have h₁ := term_reg hK he hG hV ν false
  have h₂ := term_reg hK he hG hV ν true
  have hx := jet_reg he δ w
  have hs := congrArg (fun a => pair (jet δ w e) (jet δ w a)) heq
  rw [jet_add hp hr, jet_smul (add_reg h₁ h₂), jet_add h₁ h₂,
    pair_add hx (jet_reg hp _ _) (jet_reg hr _ _), pair_smul,
    pair_add hx (jet_reg h₁ _ _) (jet_reg h₂ _ _)] at hs
  have ht := term_pair_le hδ hν hC hH hA hB hU hK he hG hv hm ha hb hw
  have h₀ := transport_pair he hV hd w
  have hj := pair_le hx (jet_reg hr δ w)
  linarith only [hs, h₀, (abs_le.mp (ht false)).1, (abs_le.mp (ht true)).1,
    (abs_le.mp hj).1]

/-- The geometric multiplicity is a fixed dimension and order constant. -/
def growth (ν C H A B : ℝ) : ℝ :=
  (indices 6).card * (128 * (H + ν * C * (A + 2 * B)))


theorem spatial_le (hδ : 0 < δ) (hν : 0 ≤ ν) (hC : 0 ≤ C) (hH : 0 ≤ H)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hU : ∀ i, Operator δ C (U i))
    (hK : ∀ i, Operator δ C (K i)) (he : SmoothPeriodic e) (hG : SmoothPeriodic G)
    (hp : SmoothPeriodic p) (hr : SmoothPeriodic r)
    (hv : ∀ i, SmoothPeriodic (v i)) (hm : ∀ i, Margin δ (v i) e H)
    (ha : SupBound δ 4 e A) (hb : SupBound δ 7 G B)
    (hd : FourierDeriv.divergence (physical δ (velocity ν U v e G)) = 0)
    (heq : ErrorEquation δ ν K (velocity ν U v e G) e G p r) :
    (∑ w ∈ indices 6, pair (jet δ w e) (jet δ w p)) / δ ^ 2 ≤
      growth ν C H A B * energy δ e + size δ r * size δ e := by
  have h := Finset.sum_le_sum (s := indices 6) fun w hw =>
    word_le hδ hν hC hH hA hB hU hK he hG hp hr hv hm ha hb hd heq (indices_length hw)
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at h
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt (indices 6)
    (fun w => l2 (jet δ w e)) (fun w => l2 (jet δ w r))
  simp only [l2_sq, raw_sum hδ, Real.sqrt_sq
    (mul_nonneg hδ.le (size_nonneg _ _))] at hcs
  apply (div_le_iff₀ (sq_pos_of_pos hδ)).mpr
  apply (h.trans (add_le_add le_rfl hcs)).trans_eq
  rw [← size_sq, growth]
  ring

end GsqgSingular.GlobalEnergy

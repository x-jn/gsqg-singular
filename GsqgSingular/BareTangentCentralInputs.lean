/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.BareTangentInterior
public import GsqgSingular.BareTangentMatched
public import GsqgSingular.BareTangentYoungCore

@[expose] public section

/-!
# Physical inputs to the central comparison

Time may be as large as a power of the first length. The rate,
longitudinal stretch and shear bounds are all uniform in the number
of strips used to define the exterior field.
-/

noncomputable section
open Real Set Filter
namespace GsqgSingular.BareTangent

open MovingFrame Scales LayerScale FrameChain
open Causal.Observed (matrix)
open RecoveryEnergy (Plateaus span stretch Matched outerVelocity)
open GlobalEnergy (factor)

variable {α b first B c C c' C' S τ : ℝ} {n i : ℕ} {y : ℕ → Stage b}
    {Ω : ℕ → Schauder.Window} {z : TrialUpdate.Trials Ω α b first c C}

theorem central_chi (hb : 0 < b) (hC : 2*C ≤ Q b (i+1))
    (h : (y i).admissible c C τ i)
    {t : ℝ} (ht : t ∈ Icc 0 (T b)) :
    |stretch y i t| ≤ Q b (i+1)^4 := by
  have he := FirstStretch.unit_norm ((y i).F.unit _ ht)
  have hh := (H_le_Q_cube b i).trans
    (pow_le_pow_left₀ (Q_pos b i).le ((Q_strictMono hb).monotone (Nat.le_succ i)) 3)
  apply (FirstStretch.dot_matrix ((y i).M t) ((y i).F.e t) ((y i).F.e t)).trans
  refine (mul_le_of_le_one_right (by positivity) he).trans
    ((mul_le_of_le_one_right (by positivity) he).trans ?_)
  calc
    _ ≤ 2*C * H b i := by linarith only [h.size _ ht]
    _ ≤ Q b (i+1) * Q b (i+1)^3 :=
      mul_le_mul hC hh (H_pos b i).le (Q_pos _ _).le
    _ = _ := by ring

theorem doubled_chi {q x : ℝ} (hq : 4 ≤ q) (hx : |x| ≤ q^4) :
    2*x ≤ q^8 := by
  have hq' : 1 ≤ q := by linarith only [hq]
  have h₂ : 2 ≤ q^4 := (show 2 ≤ q by linarith only [hq]).trans
    (le_self_pow₀ hq' (by decide : (4:ℕ) ≠ 0))
  exact ((mul_le_mul_of_nonneg_left ((le_abs_self x).trans hx) zero_le_two).trans
    (mul_le_mul_of_nonneg_right h₂ (by positivity))).trans_eq (by ring)

theorem central_plateaus {ha : 1 < α} {hu : α < 2}
    (h : Plateaus ha hu B S n z y) (hf : 0 < first)
    (hf' : first ≤ 1) (hi : i ≤ n) :
    OldField.PlateauPrefix ha hu B n z y i 1 S := by
  intro t ht j hj x hx hy
  apply h t ht j (hj.trans hi) x _ hy
  cases j with
  | zero =>
    change |x.1| ≤ (π+1)/first
    change |x.1| ≤ 1 + 1/4 at hx
    rw [le_div_iff₀ hf]
    exact (mul_le_of_le_one_right (abs_nonneg _) hf').trans (by linarith only [pi_gt_three,hx])
  | succ _ => exact hx

set_option maxHeartbeats 600000 in
theorem eventually_central_inputs (ha : 1 < α) (hu : α < 2) (hc : 0 < c) (C C' floor : ℝ) :
    ∀ᶠ b : ℝ in atTop, ∀ {Ω : ℕ → Schauder.Window} {first B S τ c' : ℝ} {n : ℕ}
      {z : TrialUpdate.Trials Ω α b first c C} {y : ℕ → Stage b},
      0 < first → first ≤ 1 → L b 0 ^ (-floor) ≤ first ^ α →
      Growth b c' C' n (lengths y) → Matched n z y → S ≤ T b →
      Plateaus ha hu B S n z y → ∀ i, i+1 ≤ n → (y i).admissible c C τ i →
      EqOn (y i).M (matrix ha hu.le B (T_pos b) n z i) (Icc 0 S) →
      let F := (y i).F
      let q := Q b (i+1)
      let D := exp (α/100 * √(L b i))
      let ν := fun t => factor α (Schauder.amplitude z (i+1)) (span y first t (i+1))
      let U := outerVelocity ha hu B n z y i
      S ≤ q ∧ ContinuousOn F.g (Icc 0 S) ∧ ContinuousOn (stretch y i) (Icc 0 S) ∧
      (∀ t ∈ Icc 0 S, 0 < F.g t) ∧
      (∀ t ∈ Ioo 0 S, HasDerivAt F.g (stretch y i t * F.g t) t) ∧
      (∀ t ∈ Icc 0 S, ∀ u ∈ Icc t S, F.g t ≤ 2*F.g u) ∧
      (∀ t ∈ Icc 0 S, |stretch y i t| ≤ q^4) ∧
      (∀ t ∈ Icc 0 S, 2*stretch y i t ≤ q^8) ∧
      (∀ t ∈ Icc 0 S, |ν t| ≤ q^4) ∧
      (∀ t ∈ Icc 0 S, (shear ((y i).M t) (F.e t))^2 ≤ 2*q^8) ∧
      ∀ t ∈ Icc 0 S, ∀ x, ‖x‖ ≤ D*q^900 → ‖F.residual (w b i) U t x‖ ≤ 1 := by
  obtain ⟨A,hA,hA'⟩ := eventually_exterior ha hu hc C C' floor
  filter_upwards [hA',eventually_size ha hu,central_decay ha hA,
    eventually_gt_atTop 0, OldField.eventually_Q (2*C)] with b hext hsize hdecay hb hC
  intro Ω first B S τ c' n z y hf hf' hfloor hg heq hS hp i hj had hM F q D ν U
  have hi := Nat.le_of_succ_le hj
  obtain ⟨hq,hr,_,hT⟩ := hsize i
  have hD : 0 < D := exp_pos _
  have hq' : 1 ≤ q := one_le_Q _ _
  have hq₀ : 0 < q := Q_pos _ _
  have hsub : Icc 0 S ⊆ Icc 0 (T b) := Icc_subset_Icc_right hS
  have hχ (t : ℝ) (ht : t ∈ Icc 0 S) := central_chi hb (hC (i+1)) had (hsub ht)
  have hext' (t : ℝ) (ht : t ∈ Icc 0 S) :=
    hext first hf hfloor Ω z B n y hg heq hS le_rfl i hi
      (central_plateaus hp hf hf' hi) t ht (hM ht)
  refine ⟨hS.trans hT, ?_, ?_, fun t ht => F.positive t (hsub ht), ?_, ?_,
    hχ, fun t ht => doubled_chi hq (hχ t ht), ?_, ?_, ?_⟩
  · exact fun t ht => (F.dg t (hsub ht)).continuousWithinAt.mono hsub
  · have he : ContinuousOn F.e (Icc 0 S) :=
      fun t ht => (F.de t (hsub ht)).continuousWithinAt.mono hsub
    have hv := (had.cont.mono hsub).clm_apply he
    exact (he.fst.mul hv.fst).add (he.snd.mul hv.snd)
  · intro t ht
    exact (F.dg t (hsub (Ioo_subset_Icc_self ht))).hasDerivAt
      (Icc_mem_nhds ht.1 (ht.2.trans_le hS))
  · exact fun t ht u htu => hg.ratio i hi t u ht.1 htu.1 (htu.2.trans hS)
  · intro t ht
    exact (matched_rate ha hu hf hg heq hS hj t ht).trans
      ((mul_le_mul hq (H_le_Q_cube b (i+1)) (H_pos _ _).le hq₀.le).trans_eq (by dsimp [q]; ring))
  · intro t ht
    have hh : |shear ((y i).M t) (F.e t)| ≤ q^4 := (hext' t ht).1
    rw [← sq_abs]
    exact (pow_le_pow_left₀ (abs_nonneg _) hh 2).trans
      (by rw [← pow_mul]; exact le_mul_of_one_le_left (by positivity) one_le_two)
  · intro t ht x hx
    have hv : ‖F.residual (w b i) U t x‖ ≤ D ^ (-(α-1)/2) * A :=
      exterior_value (hext' t ht).2 (by linarith only [hr]) x
        (hx.trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_right₀ hq' (by decide : 900 ≤ 1000)) hD.le))
    exact hv.trans ((le_mul_of_one_le_right (by positivity) hq').trans
      ((hdecay i).trans (by norm_num)))

theorem eventually_central_solenoidal (ha : 1 < α) (hu : α < 2) (hc : 0 < c) (C floor : ℝ) :
    ∀ᶠ b : ℝ in atTop, ∀ {Ω : ℕ → Schauder.Window} {first c' C' : ℝ} {n : ℕ}
      {z : TrialUpdate.Trials Ω α b first c C} {y : ℕ → Stage b},
      0 < first → L b 0 ^ (-floor) ≤ first ^ α →
      Growth b c' C' n (lengths y) → Matched n z y →
      ∀ (B : ℝ) (i : ℕ), i ≤ n → ∀ t ∈ Icc 0 (T b),
        OldField.Solenoidal (outerVelocity ha hu B n z y i t) := by
  filter_upwards [TrialWidths.eventually_tail (zero_lt_one.trans ha) hc C floor] with b ht
  intro Ω first c' C' n z y hf hfloor hg he B i hi t h
  exact OldFlow.row_solenoidal ha hu B hf hg (ht first hfloor Ω z n) he hi h

theorem interior_width {q D w₀ g : ℝ} (hq : 4 ≤ q) (hD : 0 < D) (hw : 0 < w₀)
    (hr : w₀*(D*q^1000) ≤ 1) (hg : 1 ≤ 2*g) :
    2*(w₀/g)*(D*q^900) < 1 := by
  have hq' : 1 ≤ q := by linarith only [hq]
  have hq₀ : 0 < q := by linarith only [hq]
  have hg₀ : 0 < g := by linarith only [hg]
  have h₁ : w₀/g ≤ 2*w₀ := (div_le_iff₀ hg₀).mpr
    (by linarith only [mul_le_mul_of_nonneg_left hg hw.le])
  have h₂ : 4 < q^100 := lt_of_lt_of_le (show 4 < q^2 by nlinarith only [hq])
    (pow_le_pow_right₀ hq' (by decide : 2 ≤ 100))
  calc
    _ ≤ 2*(2*w₀)*(D*q^900) := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left h₁ zero_le_two) (by positivity)
    _ = 4 * (w₀*(D*q^900)) := by ring
    _ < q^100 * (w₀*(D*q^900)) := mul_lt_mul_of_pos_right h₂ (by positivity)
    _ = w₀*(D*q^1000) := by ring
    _ ≤ 1 := hr

theorem eventually_central_cell (ha : 1 < α) (hu : α < 2) :
    ∀ᶠ b : ℝ in atTop, ∀ {c C : ℝ} {n : ℕ} {y : ℕ → Stage b},
      Growth b c C n (lengths y) → ∀ i ≤ n, ∀ t ∈ Icc 0 (T b),
      let R := exp (α/100 * √(L b i)) * Q b (i+1)^900
      ∀ x : Point, ‖x‖ ≤ 4*R → (y i).F.A (w b i) t x ∈ cell := by
  filter_upwards [eventually_size ha hu] with b hb
  intro c C n y hg i hi t ht R x hx
  have hgt : 1 ≤ 2*(y i).F.g t := by
    rw [← (y i).F.g_zero]
    exact hg.ratio i hi 0 t le_rfl ht.1 ht.2
  exact young_cell (p := y i) (i := i) (D := R) ht (interior_width (hb i).1 (exp_pos _) (w_pos b i) (hb i).2.2.1 hgt) hx

end GsqgSingular.BareTangent

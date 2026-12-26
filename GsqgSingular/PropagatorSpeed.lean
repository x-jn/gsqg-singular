module

public import GsqgSingular.PropagatorCommutator

@[expose] public section

/-! # The pointwise jet bound for the physical graph operator

The constant in the residual is fixed before choosing a frequency,
a shear, a cutoff, a point of the strip, or the solution and source.
-/

noncomputable section
namespace GsqgSingular.Propagator.StripProfile

open Set Horizontal.VerticalJet

variable {ε α C D B δ : ℝ} {φ : ℝ → ℝ} {M j : ℕ} (w : StripProfile α ε φ)

def speedCost (φ : ℝ → ℝ) (α C k B δ : ℝ) (j : ℕ) (u n : Jet (domain ε) M) :=
  (‖component _ M j n‖ + C * δ^(2-α)*‖component _ M j u‖ +
    C*(1+B+δ^(2-α-1))*lowerNorm φ u j) * |k|

def SpeedEstimate (M : ℕ) (C : ℝ) : Prop :=
  ∀ (k B δ : ℝ), 0 ≤ B → δ ∈ Ioc 0 1 → ∀ j ≤ M, ∀ (u n : Jet (domain ε) M)
    (y : domain ε), jetSpeed j y u (w.generatorCLM M k B u + (Complex.I*k) • n)
      (w.angular k B y) ≤ speedCost φ α C k B δ j u n

private theorem add_cost {J L V W : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D) (hB : 0 ≤ B)
    (hV : 0 ≤ V) (hW : 0 ≤ W) (hJ : 0 ≤ J) (hL : 0 ≤ L) (N : ℝ) :
    N + C*(V*J + W*L) + D*(1+B)*L ≤
      N + (C+D)*V*J + (C+D)*(1+B+W)*L := by
  have hle : 0 ≤ D*V*J + C*(1+B)*L + D*W*L := by positivity
  linarith only [hle]

theorem speed_estimate (M : ℕ) : ∃ C > 0, w.SpeedEstimate M C := by
  obtain ⟨C,hC,h⟩ := ev_cut w.lower w.upper w.bump w.width w.thin M
  have hD := w.commutatorBound_nonneg M
  refine ⟨C+w.commutatorBound M,add_pos_of_pos_of_nonneg hC hD,?_⟩
  intro k B δ hB hδ j hj u n y
  have hc := h k u δ hδ j hj
  rw [← w.kernel_apply] at hc
  refine (w.speed_algebra k B j u n y).trans (mul_le_mul_of_nonneg_right
    ((add_le_add (add_le_add le_rfl hc) (w.shear_remainder u hj hB)).trans ?_)
    (abs_nonneg _))
  exact add_cost hC.le hD hB (Real.rpow_nonneg hδ.1.le _) (Real.rpow_nonneg hδ.1.le _)
    (norm_nonneg _) (lowerNorm_nonneg _ _ _) _

theorem lowerNorm_le (φ : ℝ → ℝ) (u : Jet (domain ε) M) (j : ℕ) :
    lowerNorm φ u j ≤ GraphKernel.tau (signedProfile φ) (Horizontal.value 0 u) +
      ∑ i ∈ Finset.range j, ‖component _ M i u‖ := by
  unfold lowerNorm
  split
  · exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => norm_nonneg _)
  · exact le_add_of_nonneg_left (Real.sqrt_nonneg _)

private theorem speed_dir {m k A : ℝ} (h : w.SpeedEstimate M C)
    (hC : 0 ≤ C) (hB : 0 ≤ B) (hδ : δ ∈ Ioc 0 1) (hk : 0 ≤ k)
    (hm : 0 ≤ m) (hm' : m ≤ A) (hb : B ≤ A)
    (hj : j ≤ M) (u n : Jet (domain ε) M) (y : domain ε) :
    jetSpeed j y u (w.generatorCLM M (m*k) B u + (Complex.I*↑(m*k)) • n)
      (w.angular (m*k) B y) ≤
    (A*C*δ^(2-α)*‖component _ M j u‖ +
      (A*‖component _ M j n‖ + A*C*(1+A+δ^(2-α-1)) * (GraphKernel.tau (signedProfile φ) (Horizontal.value 0 u) +
        ∑ i ∈ Finset.range j, ‖component _ M i u‖))) * k := by
  let T := GraphKernel.tau (signedProfile φ) (Horizontal.value 0 u) +
    ∑ i ∈ Finset.range j, ‖component _ M i u‖
  let J := ‖component _ M j u‖
  let N := ‖component _ M j n‖
  have hA := hm.trans hm'
  have hJ : 0 ≤ J := norm_nonneg _
  have hN : 0 ≤ N := norm_nonneg _
  have hδ' := hδ.1
  have ht : 0 ≤ T := (lowerNorm_nonneg φ u j).trans (lowerNorm_le φ u j)
  have hl : C*(1+B+δ^(2-α-1))*lowerNorm φ u j ≤ C*(1+A+δ^(2-α-1))*T :=
    mul_le_mul (mul_le_mul_of_nonneg_left (by gcongr) hC)
      (lowerNorm_le φ u j) (lowerNorm_nonneg φ u j) (by positivity)
  refine (h _ _ _ hB hδ j hj u n y).trans ?_
  rw [speedCost,abs_of_nonneg (mul_nonneg hm hk),← mul_assoc]
  refine mul_le_mul_of_nonneg_right (le_trans (mul_le_mul
    (add_le_add le_rfl hl) hm' hm (by positivity)) ?_) hk
  change (N + C*δ^(2-α)*J + C*(1+A+δ^(2-α-1))*T) * A ≤
    A*C*δ^(2-α)*J + (A*N + A*C*(1+A+δ^(2-α-1))*T)
  exact le_of_eq (by ring)

def earlyCost (α A C δ : ℝ) := A+A*C*(1+A+δ^(2-α-1))

def lateCost (A C : ℝ) := A+A*C*(2+A)

variable {m k A : ℝ}

private theorem combine_cost {N T Y : ℝ} (ha : 0 ≤ A) (hC : 0 ≤ C)
    (hN : 0 ≤ N) (hT : 0 ≤ T) (hy : 0 ≤ Y) :
    A*N + A*C*Y*T ≤ (A+A*C*Y)*(N+T) := by
  linarith only [show 0 ≤ A*T + A*C*Y*N by positivity]

/-- On the early interval only the highest-order coefficient is absorbed. -/
theorem speed_early (h : w.SpeedEstimate M C)
    (hC : 0 ≤ C) (hB : 0 ≤ B) (hδ : δ ∈ Ioc 0 1) (hk : 0 ≤ k)
    (hm : 0 ≤ m) (hm' : m ≤ A) (hb : B ≤ A)
    (hj : j ≤ M) (u n : Jet (domain ε) M) (y : domain ε) :
    jetSpeed j y u (w.generatorCLM M (m*k) B u + (Complex.I*↑(m*k)) • n)
      (w.angular (m*k) B y) ≤
    (A*C*δ^(2-α)*‖component _ M j u‖ + earlyCost α A C δ *
      (‖component _ M j n‖ + (GraphKernel.tau (signedProfile φ) (Horizontal.value 0 u) +
        ∑ i ∈ Finset.range j, ‖component _ M i u‖))) * k := by
  have hA := hm.trans hm'
  have hδ' := hδ.1
  refine (w.speed_dir h hC hB hδ hk hm hm' hb hj u n y).trans
    (mul_le_mul_of_nonneg_right (add_le_add le_rfl ?_) hk)
  exact combine_cost hA hC (norm_nonneg _)
    ((lowerNorm_nonneg φ u j).trans (lowerNorm_le φ u j)) (by positivity)

theorem lateCost_nonneg (hA : 0 ≤ A) (hC : 0 ≤ C) : 0 ≤ lateCost A C := by
  unfold lateCost
  positivity

private theorem late_cost {N T Y : ℝ} (hA : 0 ≤ A) (hC : 0 ≤ C)
    (hN : 0 ≤ N) (hT : 0 ≤ T) (hY : 1 ≤ Y) :
    A*N + A*C*(1+A+Y)*T ≤ lateCost A C*(N+Y*T) := by
  have hy : 1+A+Y ≤ (2+A)*Y := by nlinarith
  have h₁ : A ≤ lateCost A C := le_add_of_nonneg_right (by positivity)
  have h₂ : A*C*(2+A) ≤ lateCost A C := le_add_of_nonneg_left hA
  rw [mul_add (lateCost A C)]
  refine add_le_add (mul_le_mul_of_nonneg_right h₁ hN) ?_
  have hy₀ := zero_le_one.trans hY
  calc
    _ ≤ A*C*((2+A)*Y)*T := by gcongr
    _ = A*C*(2+A)*(Y*T) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h₂ (by positivity)

/-- On the late interval the large factor δ^(β−1) only multiplies the
lower-order terms. In particular the source coefficient stays uniform. -/
theorem speed_late (h : w.SpeedEstimate M C)
    (hC : 0 ≤ C) (hB : 0 ≤ B) (hδ : δ ∈ Ioc 0 1) (hk : 0 ≤ k)
    (hm : 0 ≤ m) (hm' : m ≤ A) (hb : B ≤ A)
    (hj : j ≤ M) (u n : Jet (domain ε) M) (y : domain ε) :
    jetSpeed j y u (w.generatorCLM M (m*k) B u + (Complex.I*↑(m*k)) • n)
      (w.angular (m*k) B y) ≤
    (lateCost A C*δ^(2-α)*‖component _ M j u‖ + lateCost A C *
      (‖component _ M j n‖ + δ^(2-α-1)*(GraphKernel.tau (signedProfile φ) (Horizontal.value 0 u) +
        ∑ i ∈ Finset.range j, ‖component _ M i u‖))) * k := by
  have hA := hm.trans hm'
  have hδ' := hδ.1
  have hAC : A*C ≤ lateCost A C := by
    have he : 0 ≤ A*C*(1+A) := by positivity
    unfold lateCost
    linarith only [he,hA]
  refine (w.speed_dir h hC hB hδ hk hm hm' hb hj u n y).trans
    (mul_le_mul_of_nonneg_right (add_le_add ?_ ?_) hk)
  · gcongr
  · apply late_cost hA hC (norm_nonneg _) ((lowerNorm_nonneg φ u j).trans (lowerNorm_le φ u j))
    exact Real.one_le_rpow_of_pos_of_le_one_of_nonpos hδ' hδ.2 (by linarith only [w.lower])

end GsqgSingular.Propagator.StripProfile

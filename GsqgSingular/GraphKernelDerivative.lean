/- Adapted from Jianuo Xu, x-jn/gsqg-blowup, Gsqg/Multilinear.lean,
   commit 5315524442723829cee65b04dccfa85617ac1f0a. CC BY 4.0.
   Vertical differentiation for one free slot at fixed frequencies. -/
module

public import GsqgSingular.GraphKernelMode

@[expose] public section

/-!
# Moving both vertical arguments of the graph differences together

All integrals have the same displacement variable z. At a boundary of
the support the derivative of the whole product is zero, regardless of
the extension used for an individual jet.
-/

noncomputable section
open MeasureTheory Set Filter Function
open scoped Topology

namespace GsqgSingular.GraphKernel
variable {ι : Type*} [Fintype ι] {α c ω y Q Q' : ℝ} {χ : ℝ → ℝ} {q q' : ℝ → ℂ}
    {E J : Set ℝ} {k : ι → ℝ} {a a' : ι → ℝ → ℂ}

/-- Differentiation under an integral on a closed interval, including
both one-sided derivatives. The derivative bound is uniform only on
the specified convex component. -/
theorem derivative_within_integral {X : Type*} [MeasurableSpace X]
    {ν : Measure X} {J : Set ℝ} (hj : Convex ℝ J) (hy : y ∈ J)
    {F D : ℝ → X → ℂ} {b : X → ℝ}
    (hi : ∀ u ∈ J, Integrable (F u) ν)
    (hd : ∀ k, ∀ u ∈ J, HasDerivWithinAt (fun t => F t k) (D u k) J u)
    (hb : ∀ k, ∀ u ∈ J, ‖D u k‖ ≤ b k) (hbi : Integrable b ν) :
    HasDerivWithinAt (fun t => ∫ k, F t k ∂ν) (∫ k, D y k ∂ν) J y := by
  rw [hasDerivWithinAt_iff_tendsto_slope]
  let S (t : ℝ) (k : X) := slope (fun u => F u k) y t
  have hlim : Tendsto (fun t => ∫ k, S t k ∂ν) (𝓝[J \ {y}] y) (𝓝 (∫ k, D y k ∂ν)) := by
    refine tendsto_integral_filter_of_dominated_convergence b ?_ ?_ hbi ?_
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact (((hi t ht.1).sub (hi y hy)).smul ((t-y)⁻¹)).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with t ht
      refine Eventually.of_forall fun k => ?_
      have hpos : 0 < ‖t-y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr ht.2)
      unfold S
      rw [slope_def_module, norm_smul, norm_inv, inv_mul_le_iff₀ hpos, mul_comm]
      exact hj.norm_image_sub_le_of_norm_hasDerivWithin_le (hd k) (hb k) hy ht.1
    · exact Eventually.of_forall fun k => hasDerivWithinAt_iff_tendsto_slope.mp (hd k y hy)
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  simp only [S, slope_def_module, integral_smul, integral_sub (hi t ht.1) (hi y hy)]

/-- A different free index may be used for each term of a derivative. -/
def Controlled (E : Set ℝ) (ω : ℝ) (k : ι → ℝ) (a : ι → ℝ → ℂ) : Prop :=
  ∃ i W A, Inputs E ω k a i W A

theorem Controlled.integrable (ha : 1 < α) (hb : α < 2) (hc : 0 ≤ c)
    (hχ : Measurable χ) (hχb : ∀ r, |χ r| ≤ 1)
    (hq : Profile E q Q) (h : Controlled E ω k a) (hy : y ∈ E) :
    Integrable (modeDensity α c χ q ω k a y) strip := by
  obtain ⟨i,W,A,H⟩ := h
  exact modeDensity_integrable ha hb hc hχ hχb hq H hy

theorem Controlled.dominated (ha : 1 < α) (hb : α < 2) (hc : 0 ≤ c)
    (hχb : ∀ r, |χ r| ≤ 1) (hq : Profile E q Q) (h : Controlled E ω k a) :
    ∃ b : Point → ℝ, Integrable b strip ∧
      ∀ z, ∀ u ∈ E, ‖modeDensity α c χ q ω k a u z‖ ≤ b z := by
  obtain ⟨i,W,A,H⟩ := h
  refine ⟨_, (majorant_integrable ha hb 3).const_mul (c * Q * 8 ^ Fintype.card ι * (∏ j, A j)),
    fun z u hu => ?_⟩
  exact (le_mul_of_one_le_left (norm_nonneg _) H.positive).trans
    (modeDensity_bound ha hb hc hχb hq H hu z)

variable [DecidableEq ι]

theorem interior_derivative (α c ω : ℝ) (χ : ℝ → ℝ) (k : ι → ℝ) (z : Point)
    (h₁ : ∀ j, HasDerivWithinAt (a j) (a' j y) J y)
    (h₂ : ∀ j, HasDerivAt (a j) (a' j (y-z.2)) (y-z.2))
    (hq : ∀ u, HasDerivAt q (q' u) u) :
    HasDerivWithinAt (fun u => modeDensity α c χ q ω k a u z)
      (modeDensity α c χ q' ω k a y z +
        ∑ j, modeDensity α c χ q ω k (update a j (a' j)) y z) J y := by
  have hδ (j : ι) : HasDerivWithinAt (fun u => delta ω (k j) u (a j) z)
      (delta ω (k j) y (a' j) z) J y := by
    have h := (h₂ j).scomp y ((hasDerivAt_id' y).sub_const z.2)
    simp only [Function.comp_def, one_smul] at h
    exact (h₁ j).sub (h.const_mul _).hasDerivWithinAt
  have ht := HasDerivWithinAt.fun_finsetProd (u := Finset.univ)
    (f := fun j u => delta ω (k j) u (a j) z) (fun j _ => hδ j)
  have hK := (coefficient_hasDerivAt (Fintype.card ι - 1) α c y χ hq z).hasDerivWithinAt (s := J)
  convert! hK.mul ht using 1
  unfold modeDensity
  rw [Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [smul_eq_mul, ← Finset.prod_erase_mul _ _ (Finset.mem_univ j : j ∈ (Finset.univ : Finset ι)),
    Function.update_self]
  congr 2
  apply Finset.prod_congr rfl
  intro l hl
  rw [Function.update_of_ne (Finset.mem_erase.mp hl).1]

theorem modeDensity_derivative (α c : ℝ) (χ : ℝ → ℝ) (z : Point)
    (hy : y ∈ J) (hJ : J ⊆ E)
    (h₁ : ∀ j, ∀ u ∈ E, HasDerivWithinAt (a j) (a' j u) E u)
    (hq : ∀ u, HasDerivAt q (q' u) u)
    (hv : ∀ u ∉ interior E, q u = 0 ∧ q' u = 0)
    (h : Controlled E ω k a) :
    HasDerivWithinAt (fun u => modeDensity α c χ q ω k a u z)
      (modeDensity α c χ q' ω k a y z +
        ∑ j, modeDensity α c χ q ω k (update a j (a' j)) y z) J y := by
  by_cases hz : y-z.2 ∈ interior E
  · exact interior_derivative α c ω χ k z (fun j => (h₁ j _ (hJ hy)).mono hJ)
      (fun j => (h₁ j _ (interior_subset hz)).hasDerivAt (mem_interior_iff_mem_nhds.mp hz)) hq
  obtain ⟨i,W,A,H⟩ := h
  let K := coefficient (Fintype.card ι - 1) α c χ
  have hz₀ : K q y z = 0 := by simp [K, coefficient, (hv _ hz).1]
  have hz₁ : K q' y z = 0 := by simp [K, coefficient, (hv _ hz).2]
  have hK : HasDerivWithinAt (fun u => K q u z) (K q' y z) J y :=
    (coefficient_hasDerivAt _ α c y χ hq z).hasDerivWithinAt
  rw [hasDerivWithinAt_iff_tendsto_slope]
  have hk := hasDerivWithinAt_iff_tendsto_slope.mp hK
  rw [hz₁] at hk
  unfold K at hz₀ hz₁
  simp only [modeDensity, hz₀, hz₁, zero_mul, Finset.sum_const_zero, add_zero]
  let d := ∏ j, 2 * A j * max 1 (PV.radius z)
  refine squeeze_zero_norm' (a := fun t => ‖slope (fun u => K q u z) y t‖ * d) ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with t ht
    simp only [slope_def_module, K, hz₀, zero_mul, sub_zero, norm_smul, norm_mul]
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    by_cases hn : t-z.2 ∈ E
    · exact mul_le_mul_of_nonneg_left (H.prod_bound (hJ ht.1) z hn) (norm_nonneg _)
    · have he := hv _ (fun he => hn (interior_subset he))
      simp [coefficient, he.1]
  · simpa only [norm_zero, zero_mul] using hk.norm.mul_const d

/-- Vertical Leibniz rule for the actual singular integral. The derivative
falls once on the profile or on any one of the input jets. -/
theorem mode_derivative (ha : 1 < α) (hb : α < 2) (hc : 0 ≤ c)
    (hχ : Measurable χ) (hχb : ∀ r, |χ r| ≤ 1)
    (hq : Profile E q Q) (hq' : Profile E q' Q')
    (hdq : ∀ u, HasDerivAt q (q' u) u) (hv : ∀ u ∉ interior E, q u = 0 ∧ q' u = 0)
    (hj : Convex ℝ J) (hy : y ∈ J) (hJ : J ⊆ E)
    (h₁ : ∀ j, ∀ u ∈ E, HasDerivWithinAt (a j) (a' j u) E u)
    (h : Controlled E ω k a) (hd : ∀ j, Controlled E ω k (update a j (a' j))) :
    HasDerivWithinAt (mode α c χ q ω k a)
      (mode α c χ q' ω k a y + ∑ j, mode α c χ q ω k (update a j (a' j)) y) J y := by
  obtain ⟨bq,hbq,hqle⟩ := h.dominated ha hb hc hχb hq'
  choose b hb' hle using fun j => (hd j).dominated ha hb hc hχb hq
  let T j := modeDensity α c χ q ω k (update a j (a' j))
  let D (u : ℝ) (z : Point) := modeDensity α c χ q' ω k a u z + ∑ j, T j u z
  have hbound : ∀ z, ∀ u ∈ J, ‖D u z‖ ≤ bq z + ∑ j, b j z := by
    intro z u hu
    refine (norm_add_le ..).trans (add_le_add (hqle z u (hJ hu)) ?_)
    exact (norm_sum_le ..).trans (Finset.sum_le_sum fun j _ => hle j z u (hJ hu))
  have hdiff : ∀ z, ∀ u ∈ J, HasDerivWithinAt
      (fun t => modeDensity α c χ q ω k a t z) (D u z) J u :=
    fun z _ hu => modeDensity_derivative α c χ z hu hJ h₁ hdq hv h
  have hmain := derivative_within_integral hj hy
    (F := modeDensity α c χ q ω k a) (D := D)
    (fun _ hu => h.integrable ha hb hc hχ hχb hq (hJ hu)) hdiff hbound
    (hbq.add (integrable_finsetSum _ (fun j _ => hb' j)))
  have hT (j : ι) : Integrable (T j y) strip :=
    (hd j).integrable ha hb hc hχ hχb hq (hJ hy)
  unfold D at hmain
  rw [integral_add (h.integrable ha hb hc hχ hχb hq' (hJ hy))
      (integrable_finsetSum _ (f := fun j => T j y) (fun j _ => hT j)),
    integral_finsetSum _ (f := fun j => T j y) (fun j _ => hT j)] at hmain
  exact hmain

end GsqgSingular.GraphKernel

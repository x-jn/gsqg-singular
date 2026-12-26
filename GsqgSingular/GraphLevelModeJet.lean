/- Adapted from Jianuo Xu, x-jn/gsqg-blowup, Gsqg/Multilinear.lean
   and Gsqg/ModeLeibniz.lean, commit 5315524442723829cee65b04dccfa85617ac1f0a.
   CC BY 4.0. Vertical jet argument as in GraphKernelDerivative and
   GraphKernelOrders, applied to the true periodic correction. -/
module

public import GsqgSingular.GraphLevelMode
public import GsqgSingular.GraphKernelOrders

@[expose] public section

/-!
# Total-order bounds for the actual periodic correction

Vertical differentiation is by translation of the two graph labels.
A possibly discontinuous extension of an input across a band boundary
is harmless because the profile and its derivative vanish there.
-/

noncomputable section
open Set Filter MeasureTheory Function
open scoped Real Topology

namespace GsqgSingular.GraphLevel.ErrorMode
open GraphKernel (delta strip tailMass Profile derivative_within_integral
  Tuple inc degree_le sum_inc weight_vanishes leibniz expansion value_measurable)
open Horizontal Horizontal.VerticalJet

variable {ι : Type*} [Fintype ι] {α L δ ω y Q Q' : ℝ} {q q' : ℝ → ℂ}
  {E J : Set ℝ} {k B : ι → ℝ} {a a' : ι → ℝ → ℂ}

theorem coefficient_hasDerivAt (n : ℕ) (α L δ y : ℝ)
    (hq : ∀ u, HasDerivAt q (q' u) u) (z : Point) :
    HasDerivAt (fun u => coefficient n α L δ q u z) (coefficient n α L δ q' y z) y := by
  have h := (hq (y-z.2)).scomp y ((hasDerivAt_id' y).sub_const z.2)
  simp only [Function.comp_def,one_smul] at h
  exact (h.mul_const _).neg.div_const _

theorem density_continuous (α L δ : ℝ) (ω : ℝ) (k : ι → ℝ)
    (hq : Profile E q Q) (h : Bounded a B) (hcont : ∀ j, ContinuousOn (a j) E) (z : Point) :
    ContinuousOn (fun y => density α L δ q ω k a y z) E := by
  intro y hy
  let K u := coefficient (Fintype.card ι - 1) α L δ q u z
  have ht : Tendsto K (𝓝[E] y) (𝓝 (K y)) := by
    have hq' := hq.continuous
    have hc : Continuous K := by unfold K coefficient; fun_prop
    exact hc.continuousWithinAt
  change Tendsto (fun u => density α L δ q ω k a u z) (𝓝[E] y)
    (𝓝 (density α L δ q ω k a y z))
  have hs (u : ℝ) (hne : K u ≠ 0) : u-z.2 ∈ E := by
    by_contra hu
    exact hne (by simp [K,coefficient,hq.support _ hu])
  by_cases hz : K y = 0
  · have he : density α L δ q ω k a y z = 0 := by
      change K y * _ = _
      rw [hz,zero_mul]
    rw [he]
    let d := 2^Fintype.card ι * ∏ i, B i
    refine squeeze_zero_norm' (a := fun u => ‖K u‖ * d) ?_ ?_
    · refine Eventually.of_forall fun u => ?_
      rw [density,norm_mul]
      exact mul_le_mul_of_nonneg_left (h.prod_bound ω k u z) (norm_nonneg _)
    · simpa only [hz,norm_zero,zero_mul] using ht.norm.mul_const d
  have hshift : Tendsto (fun u => u - z.2) (𝓝[E] y) (𝓝[E] (y - z.2)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨(continuous_sub_right _).continuousWithinAt, ?_⟩
    filter_upwards [ht.eventually_ne hz] with u hu using hs u hu
  refine ht.mul (tendsto_finsetProd _ (fun j _ => ?_))
  have h₁ := (hcont j y hy).tendsto
  have h₂ := (hcont j _ (hs y hz)).tendsto.comp hshift
  exact h₁.sub (tendsto_const_nhds.mul h₂)

theorem mode_continuous (H : Period α L δ) (ω : ℝ) (k : ι → ℝ)
    (hq : Profile E q Q) (h : Bounded a B) (hcont : ∀ j, ContinuousOn (a j) E) :
    ContinuousOn (mode α L δ q ω k a) E := by
  have ht : Integrable (fun z : Point => GraphKernel.tail α (L/2) z.1) strip :=
    (GraphKernel.tail_mass H.ha (half_pos H.pos)).1.comp_fst _
  exact continuousOn_of_dominated (F := density α L δ q ω k a)
    (fun y _ => (density_measurable H hq.continuous ω k h y).aestronglyMeasurable)
    (fun y _ => Eventually.of_forall (density_bound H hq ω k h y))
    (ht.const_mul _) (Eventually.of_forall (density_continuous α L δ ω k hq h hcont))

variable [DecidableEq ι]

theorem interior_derivative (α L δ ω : ℝ) (k : ι → ℝ) (z : Point)
    (h₁ : ∀ j, HasDerivWithinAt (a j) (a' j y) J y)
    (h₂ : ∀ j, HasDerivAt (a j) (a' j (y-z.2)) (y-z.2))
    (hq : ∀ u, HasDerivAt q (q' u) u) :
    HasDerivWithinAt (fun u => density α L δ q ω k a u z)
      (density α L δ q' ω k a y z +
        ∑ j, density α L δ q ω k (update a j (a' j)) y z) J y := by
  have hδ (j : ι) : HasDerivWithinAt (fun u => delta ω (k j) u (a j) z)
      (delta ω (k j) y (a' j) z) J y := by
    have h := (h₂ j).scomp y ((hasDerivAt_id' y).sub_const z.2)
    simp only [Function.comp_def, one_smul] at h
    exact (h₁ j).sub (h.const_mul _).hasDerivWithinAt
  have ht := HasDerivWithinAt.fun_finsetProd (u := Finset.univ)
    (f := fun j u => delta ω (k j) u (a j) z) (fun j _ => hδ j)
  have hK := (coefficient_hasDerivAt (Fintype.card ι - 1) α L δ y hq z).hasDerivWithinAt (s := J)
  convert! hK.mul ht using 1
  unfold density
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

theorem density_derivative (α L δ : ℝ) (z : Point)
    (hy : y ∈ J) (hJ : J ⊆ E)
    (h₁ : ∀ j, ∀ u ∈ E, HasDerivWithinAt (a j) (a' j u) E u)
    (hq : ∀ u, HasDerivAt q (q' u) u)
    (hv : ∀ u ∉ interior E, q u = 0 ∧ q' u = 0)
    (h : Bounded a B) :
    HasDerivWithinAt (fun u => density α L δ q ω k a u z)
      (density α L δ q' ω k a y z +
        ∑ j, density α L δ q ω k (update a j (a' j)) y z) J y := by
  by_cases hz : y-z.2 ∈ interior E
  · exact interior_derivative α L δ ω k z (fun j => (h₁ j _ (hJ hy)).mono hJ)
      (fun j => (h₁ j _ (interior_subset hz)).hasDerivAt (mem_interior_iff_mem_nhds.mp hz)) hq
  let K := coefficient (Fintype.card ι - 1) α L δ
  have hz₀ : K q y z = 0 := by simp [K, coefficient, (hv _ hz).1]
  have hz₁ : K q' y z = 0 := by simp [K, coefficient, (hv _ hz).2]
  have hK : HasDerivWithinAt (fun u => K q u z) (K q' y z) J y :=
    (coefficient_hasDerivAt _ α L δ y hq z).hasDerivWithinAt
  rw [hasDerivWithinAt_iff_tendsto_slope]
  have hk := hasDerivWithinAt_iff_tendsto_slope.mp hK
  rw [hz₁] at hk
  unfold K at hz₀ hz₁
  simp only [density, hz₀, hz₁, zero_mul, Finset.sum_const_zero, add_zero]
  let d := 2^Fintype.card ι * ∏ i, B i
  refine squeeze_zero_norm' (a := fun t => ‖slope (fun u => K q u z) y t‖ * d) ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with t ht
    simp only [slope_def_module, K, hz₀, zero_mul, sub_zero, norm_smul, norm_mul]
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    exact mul_le_mul_of_nonneg_left (h.prod_bound ω k t z) (norm_nonneg _)
  · simpa only [norm_zero, zero_mul] using hk.norm.mul_const d

theorem mode_derivative (H : Period α L δ) (ω : ℝ) (k : ι → ℝ)
    (hq : Profile E q Q) (hq' : Profile E q' Q')
    (hdq : ∀ u, HasDerivAt q (q' u) u) (hv : ∀ u ∉ interior E, q u = 0 ∧ q' u = 0)
    (hj : Convex ℝ J) (hy : y ∈ J) (hJ : J ⊆ E)
    (h₁ : ∀ j, ∀ u ∈ E, HasDerivWithinAt (a j) (a' j u) E u)
    (h : Bounded a B) (hd : ∀ j, Bounded (update a j (a' j)) B) :
    HasDerivWithinAt (mode α L δ q ω k a)
      (mode α L δ q' ω k a y + ∑ j, mode α L δ q ω k (update a j (a' j)) y) J y := by
  let bq (z : Point) := size α L Q' B * GraphKernel.tail α (L/2) z.1
  let b (_ : ι) (z : Point) := size α L Q B * GraphKernel.tail α (L/2) z.1
  have ht : Integrable (fun z : Point => GraphKernel.tail α (L/2) z.1) strip :=
    (GraphKernel.tail_mass H.ha (half_pos H.pos)).1.comp_fst _
  have hbq : Integrable bq strip := ht.const_mul _
  have hb' (i : ι) : Integrable (b i) strip := ht.const_mul _
  let T j := density α L δ q ω k (update a j (a' j))
  let D (u : ℝ) (z : Point) := density α L δ q' ω k a u z + ∑ j, T j u z
  have hbound : ∀ z, ∀ u ∈ J, ‖D u z‖ ≤ bq z + ∑ j, b j z := by
    intro z u hu
    refine (norm_add_le ..).trans (add_le_add (density_bound H hq' ω k h u z) ?_)
    exact (norm_sum_le ..).trans (Finset.sum_le_sum fun j _ => density_bound H hq ω k (hd j) u z)
  have hdiff : ∀ z, ∀ u ∈ J, HasDerivWithinAt
      (fun t => density α L δ q ω k a t z) (D u z) J u :=
    fun z _ hu => density_derivative α L δ z hu hJ h₁ hdq hv h
  have hmain := derivative_within_integral hj hy
    (F := density α L δ q ω k a) (D := D)
    (fun u _ => density_integrable H hq ω k h u) hdiff hbound
    (hbq.add (integrable_finsetSum _ (fun j _ => hb' j)))
  have hT (j : ι) : Integrable (T j y) strip :=
    density_integrable H hq ω k (hd j) y
  unfold D at hmain
  rw [integral_add (density_integrable H hq' ω k h y)
      (integrable_finsetSum _ (f := fun j => T j y) (fun j _ => hT j)),
    integral_finsetSum _ (f := fun j => T j y) (fun j _ => hT j)] at hmain
  exact hmain

variable {m : ℕ} (T : Tuple ι m) {j : Option ι → ℕ}

def part (L δ : ℝ) (j : Option ι → ℕ) :=
  mode T.α L δ (iteratedDeriv (j none) T.q) T.ω T.k (T.factors j)

omit [DecidableEq ι] in
theorem bounded (hj : (∑ l, j l) ≤ m) :
    Bounded (T.factors j) (fun i => A T.ω (T.k i) (T.u i)) := by
  refine ⟨fun _ => value_measurable _ _, fun i y => ?_⟩
  simpa only [Tuple.factors,pow_zero,one_mul] using
    (value_le_A T.scale (T.k i) (T.u i) (h := 0) ((degree_le j (some i)).trans hj) y)

omit [DecidableEq ι] in
theorem continuous (H : Period T.α L δ) (hj : (∑ l, j l) ≤ m) :
    ContinuousOn (part T L δ j) (domain T.ε) :=
  mode_continuous H T.ω T.k (T.weight.profile ((degree_le j none).trans hj)) (bounded T hj)
    (fun _ => continuousOn_rep _ _)

theorem derivative (H : Period T.α L δ) (hj : (∑ l, j l) < m) {y : ℝ} (hy : y ∈ domain T.ε) :
    HasDerivWithinAt ((part T L δ) j) (∑ i, (part T L δ) (inc j i) y) (domain T.ε) y := by
  have ht (i : Option ι) := (degree_le j i).trans_lt hj
  have hdq (t : ℝ) : HasDerivAt (iteratedDeriv (j none) T.q)
      (iteratedDeriv (j none+1) T.q t) t := by
    rw [iteratedDeriv_succ]
    exact (T.weight.regular.differentiable_iteratedDeriv _ (Nat.cast_lt.mpr (ht _)) t).hasDerivAt
  have hv (t : ℝ) (h : t ∉ interior (domain T.ε)) :
      iteratedDeriv (j none) T.q t = 0 ∧ iteratedDeriv (j none+1) T.q t = 0 :=
    ⟨weight_vanishes T.weight.regular T.weight.support (ht none).le h,
      weight_vanishes T.weight.regular T.weight.support (ht none) h⟩
  let da := fun i => value (j (some i) + 1) (T.u i)
  have hg := (domain_geometry T.small T.upper).1
  have hd (i : ι) (t : ℝ) (h : t ∈ domain T.ε) :
      HasDerivWithinAt (T.factors j i) (da i t) (domain T.ε) t :=
    deriv_component _ _ hg (T.u i) (ht (some i)) h
  have hu (i : ι) : Bounded (update (T.factors j) i (da i)) (fun l => A T.ω (T.k l) (T.u l)) := by
    unfold da
    rw [← T.update_factors]
    exact bounded T (by rw [sum_inc]; exact hj)
  obtain ⟨J,hJ,_,hc,hy',hnear⟩ := hg y hy
  have Hder := mode_derivative H T.ω T.k
    (T.weight.profile (ht none).le) (T.weight.profile (ht none)) hdq hv hc hy' hJ hd
    (bounded T hj.le) hu
  rw [Fintype.sum_option]
  have hn : inc j none none = j none+1 := update_self ..
  have hi (i : ι) : inc j (some i) none = j none := by simp [inc]
  simp only [part, hn, hi, T.factors_none, T.update_factors]
  exact Hder.mono_of_mem_nhdsWithin hnear

/-- All components of the one-sided jet are the true iterated derivatives. -/
theorem all_orders (H : Period T.α L δ) :
    ContDiffOn ℝ m ((part T L δ) 0) (domain T.ε) ∧
    ∀ r ≤ m, EqOn (iteratedDerivWithin r ((part T L δ) 0) (domain T.ε))
      (expansion (part T L δ) r) (domain T.ε) :=
  leibniz (domain_geometry T.small T.upper).2 (fun _ hj => continuous T H hj)
    (fun _ hj _ hy => derivative T H hj hy)

def output (H : Period T.α L δ) : Jet (domain T.ε) m :=
  ofContDiffOn _ _ (domain_geometry T.small T.upper).2 ((part T L δ) 0) (all_orders T H).1

theorem output_apply (H : Period T.α L δ) (y : domain T.ε) :
    coord (domain T.ε) m 0 (output T H) y =
      mode T.α L δ T.q T.ω T.k (fun i => value 0 (T.u i)) y := by
  rw [output, coord_ofContDiffOn, Fin.val_zero, iteratedDerivWithin_zero]
  simp [part]
  rfl

theorem output_leibniz (H : Period T.α L δ) (r : Fin (m+1)) (y : domain T.ε) :
    coord (domain T.ε) m r (output T H) y =
      ∑ j ∈ distributions ι r.val, (Nat.multinomial Finset.univ j : ℂ) * (part T L δ) j y := by
  rw [output, coord_ofContDiffOn]
  exact (all_orders T H).2 r.val (Nat.le_of_lt_succ r.isLt) y.property

/-- The periodic error in the total-order norm gains precisely
L^(1-α-(n-1)), as made explicit by `cost_formula`. -/
theorem total [Nonempty ι] (H : Period T.α L δ) :
    A T.ω (∑ i, T.k i) (output T H) ≤ (m+1 : ℝ) * (Fintype.card ι + 1 : ℝ)^m *
      (size T.α L T.Q (fun i => A T.ω (T.k i) (T.u i)) * (6 * tailMass T.α (L/2))) := by
  have hQ := (T.weight.profile (Nat.zero_le _)).nonneg
  have hc := errorSize_nonneg H.ha H.hb
  have hd := errorRatio_pos H.pos
  have hp : 0 ≤ ∏ i, A T.ω (T.k i) (T.u i) :=
    Finset.prod_nonneg fun _ _ => A_nonneg T.scale _ _
  have hi : 0 ≤ 6 * tailMass T.α (L/2) := by
    rw [← GraphKernel.integral_tail H.ha (half_pos H.pos)]
    exact integral_nonneg (tail_nonneg _ _)
  refine A_of_free T.scale T.k T.order (output T H) (by unfold size; positivity)
    (fun j y => part T L δ j y) (output_leibniz T H) ?_
  intro r j hj i hfree _ y
  have hj' := (mem_distributions.mp hj).trans_le (Nat.le_of_lt_succ r.isLt)
  exact mode_bound H (T.weight.profile ((degree_le j none).trans hj')) (bounded T hj')
    i (pow_nonneg (P_nonneg T.scale _) _) (fun z => delta_free_le_A T.scale _ hfree _ y z)

end GsqgSingular.GraphLevel.ErrorMode

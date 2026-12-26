/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.BareTangentStage
public import GsqgSingular.BareTangentTime

@[expose] public section

/-!
# Time continuity of the truncated interaction

On a compact parameter interval the cutoff radii have a common upper
bound. The kernel is dominated in L¹ independently of the parameter.
Each spatial jet of a periodic continuous family is uniformly bounded
on the whole periodic lift, so the moving masks require no time derivatives.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped ContDiff
namespace GsqgSingular.BareTangent

open TorusFlow
open PV (radius radius_nonneg core near_integrable)
open PV.Convolution (mask green green_eq square square_smooth square_le square_zero)

variable {P : Type} [TopologicalSpace P] [CompactSpace P] [FirstCountableTopology P]
variable {α : ℝ} {δ r ν : P → ℝ} {O : P → Point →L[ℝ] Point} {f g : P → Field}

omit [FirstCountableTopology P] in
theorem family_uniform (hf : Family f) (hp : ∀ p, Periodic (f p)) (k : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ p x, ‖iteratedFDeriv ℝ k (f p) x‖ ≤ M := by
  obtain ⟨M, hm⟩ := (isCompact_univ.prod Gradient.cell_compact).exists_bound_of_continuousOn
    ((hf k).jet k le_rfl).continuousOn
  refine ⟨max 0 M,le_max_left _ _,?_⟩
  intro p x
  obtain ⟨y,hy,q,rfl⟩ := Quotient.exists_cell x
  rw [periodic_jet (hp p) k]
  exact (hm (p,y) ⟨trivial,hy⟩).trans (le_max_right _ _)

theorem family_convolution (hb : α < 2) (hr : ∀ p, 0 < r p) (hrc : Continuous r)
    (hO : ∀ p z, radius (O p z) = radius z) (hOc : Continuous O)
    (hf : Family f) (hp : ∀ p, Periodic (f p)) :
    Family (fun p => convolution (mask (r p) (O p) * green α) (f p)) := by
  have hF (p : P) : SmoothPeriodic (f p) := ⟨hf.slice p,hp p⟩
  let K := fun p => mask (r p) (O p) * green α
  have hK (p : P) := kernel_integrable hb (hr p) (hO p)
  obtain ⟨R,hR⟩ := isCompact_univ.exists_bound_of_continuousOn hrc.continuousOn
  let D := 2*(1+|R|)
  have hD : 0 < D := by unfold D; positivity
  have he (p : P) (y : Point) (hy : y ∉ core D) : K p y = 0 := by
    have hy' : 2*(1+|R|) < radius y := lt_of_not_ge hy
    have hp' : r p ≤ R := (le_abs_self _).trans ((Real.norm_eq_abs _).symm.le.trans (hR p trivial))
    have hmask : mask (r p) (O p) y = 0 := by
      apply square_zero
      change 2 ≤ radius ((r p)⁻¹ • O p y)
      rw [euclidean_smul, hO, abs_of_pos (inv_pos.mpr (hr p)), le_inv_mul_iff₀ (hr p)]
      linarith [le_abs_self R]
    simp [K,hmask]
  intro n
  refine ⟨fun p => (convolution_jets (hK p) (hF p)).1.1, ?_⟩
  intro k _
  let Z := fun (w : P × Point) (y : Point) =>
    K w.1 y • iteratedFDeriv ℝ k (f w.1) (w.2-y)
  have hm (w : P × Point) : AEStronglyMeasurable (Z w) (volume.restrict (core D)) := by
    have hc : Continuous (fun y => iteratedFDeriv ℝ k (f w.1) (w.2-y)) :=
      ((hf.slice w.1).continuous_iteratedFDeriv (by simp)).comp (continuous_const.sub continuous_id)
    exact ((hK w.1).aestronglyMeasurable.smul hc.aestronglyMeasurable).restrict
  obtain ⟨M,hM,hbound⟩ := family_uniform hf hp k
  let B := fun y => radius y ^ (-α) * (|PV.coefficient α / α| * M)
  have hi : IntegrableOn B (core D) := (near_integrable hb hD).mul_const _
  have hz (w : P × Point) : ∀ᵐ y ∂volume.restrict (core D), ‖Z w y‖ ≤ B y := by
    apply Eventually.of_forall
    intro y
    have hmask : |mask (r w.1) (O w.1) y| ≤ 1 := square_le _
    have hn := Real.rpow_nonneg (radius_nonneg y) (-α)
    unfold Z K B
    rw [norm_smul, Real.norm_eq_abs, Pi.mul_apply, green_eq, abs_mul, abs_mul,
      abs_neg, abs_of_nonneg hn]
    refine (mul_le_mul (mul_le_mul_of_nonneg_right hmask (by positivity))
      (hbound _ _) (norm_nonneg _) (by positivity)).trans_eq ?_
    ring
  have hc : ∀ᵐ y ∂volume.restrict (core D), Continuous fun w => Z w y := by
    apply Eventually.of_forall
    intro y
    have hk : Continuous (fun p => K p y) := by
      have h₁ : Continuous (fun p => (r p)⁻¹ • O p y) :=
        (hrc.inv₀ (fun p => (hr p).ne')).smul (hOc.clm_apply continuous_const)
      exact (square_smooth.continuous.comp h₁).mul continuous_const
    exact (hk.comp continuous_fst).smul (((hf k).jet k le_rfl).comp
      (continuous_fst.prodMk (continuous_snd.sub continuous_const)))
  have heq (w : P × Point) :
      iteratedFDeriv ℝ k (convolution (K w.1) (f w.1)) w.2 =
        ∫ y in core D, Z w y := by
    have hint : IntegrableOn (Z w) (core D) := Integrable.mono' hi (hm w) (hz w)
    ext v
    rw [ContinuousMultilinearMap.integral_apply hint, (convolution_jets (hK w.1) (hF w.1)).2]
    simp only [Z, smul_apply, smul_eq_mul]
    exact (setIntegral_eq_integral_of_forall_compl_eq_zero
      (s := core D) (fun y hy => by
        have hh : (mask (r w.1) (O w.1) * green α) y = 0 := he w.1 y hy
        rw [hh, zero_mul])).symm
  exact (continuous_of_dominated hm hz hi hc).congr (fun w => (heq w).symm)

omit [CompactSpace P] [FirstCountableTopology P] in
theorem family_scale (ha : Continuous ν) (hf : Family f) : Family (fun p => ν p • f p) :=
  ((Family.param (E := Point) ha).prod hf).post (g := fun p : ℝ × ℝ => p.1 * p.2)
    (contDiff_fst.mul contDiff_snd)

theorem family_potential (hb : α < 2) (hδ : ∀ p, 0 < δ p) (hδc : Continuous δ)
    (hr : ∀ p, 0 < r p) (hrc : Continuous r)
    (hO : ∀ p z, radius (O p z) = radius z) (hOc : Continuous O)
    (hf : Family f) (hp : ∀ p, Periodic (f p)) :
    Family (fun p => potential α (δ p) (r p) (O p) (f p)) :=
  family_scale (ν := fun p => (δ p)^(α-2))
    (hδc.rpow_const (fun p => Or.inl (hδ p).ne'))
    (family_convolution hb hr hrc hO hOc hf hp)


omit [CompactSpace P] [FirstCountableTopology P] in
theorem family_sum {ι : Type} {I : Finset ι} {F : P → ι → Field}
    (hf : ∀ i ∈ I, Family (fun p => F p i)) :
    Family (fun p => ∑ i ∈ I, F p i) := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact Family.constant (contDiff_const (c := (0:ℝ)))
  | @insert i I hi ih =>
    simp only [Finset.sum_insert hi]
    exact ((hf i (Finset.mem_insert_self _ _)).prod (ih (fun j h => hf j
      (Finset.mem_insert_of_mem h)))).post (g := fun p => p.1+p.2) (contDiff_fst.add contDiff_snd)

omit [CompactSpace P] [FirstCountableTopology P] in
theorem family_d (hf : Family f) (v : Point) : Family (fun p => d (f p) v) :=
  hf.deriv.post (g := fun L : Point →L[ℝ] ℝ => L v) (contDiff_id.clm_apply contDiff_const)

omit [CompactSpace P] [FirstCountableTopology P] in
theorem family_bracket (hδ : Continuous δ) (hf : Family f) (hg : Family g) :
    Family (fun p => bracket (δ p) (f p) (g p)) := by
  have h (u v : Point) : Family (fun p => d (f p) u * d (g p) v) :=
    ((family_d hf u).prod (family_d hg v)).post (g := fun p : ℝ × ℝ => p.1 * p.2)
      (contDiff_fst.mul contDiff_snd)
  exact family_scale (ν := fun p => (δ p)^2) (hδ.pow 2)
    (((h (1,0) (0,1)).prod (h (0,1) (1,0))).post (g := fun p : ℝ × ℝ => p.1-p.2)
      (contDiff_fst.sub contDiff_snd))

theorem family_diagonal (hb : α < 2) (hδ : ∀ p, 0 < δ p) (hδc : Continuous δ)
    (hr : ∀ p, 0 < r p) (hrc : Continuous r) (hν : Continuous ν)
    (hO : ∀ p z, radius (O p z) = radius z) (hOc : Continuous O)
    {F : P → ℕ → Field} {i : ℕ} (hf : ∀ j ≤ i, Family (fun p => F p j))
    (hp : ∀ j ≤ i, ∀ p, Periodic (F p j)) :
    Family (fun p => diagonal α (δ p) (r p) (ν p) (O p) (F p) i) := by
  refine family_sum (I := Finset.antidiagonal i)
    (F := fun p => pair α (δ p) (r p) (ν p) (O p) (F p)) ?_
  intro q hq
  have h := Finset.mem_antidiagonal.mp hq
  exact family_scale hν (family_bracket hδc
    (family_potential hb hδ hδc hr hrc hO hOc (hf q.1 (by omega)) (hp q.1 (by omega)))
    (hf q.2 (by omega)))

end GsqgSingular.BareTangent

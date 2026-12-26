/- Adapted from Jianuo Xu, https://github.com/x-jn/gsqg-blowup, Gsqg/VerticalProduct.lean,
   commit 5315524442723829cee65b04dccfa85617ac1f0a. CC BY 4.0.
   https://creativecommons.org/licenses/by/4.0/
   Imports and namespace changed for the present strip construction. -/
module

public import GsqgSingular.Horizontal.VerticalJet
public import GsqgSingular.Horizontal.StarProduct
public import Mathlib.Data.Nat.Choose.Sum

@[expose] public section

/-!
# Vertical multiplication in Cᵐ(E) and its horizontal Fourier transform

The product is bilinear on the closed subspace, not just on independent
coordinate arrays. Pascal's identity gives consistency of each successive
one-sided derivative.
-/

open Set Filter MeasureTheory
open scoped ENNReal
noncomputable section
namespace GsqgSingular.Horizontal.VerticalJet

/-- Pascal's identity in a form suitable for differentiating the
finite Leibniz sum. -/
theorem pascal_sum {A : Type*} [AddCommGroup A] [Module ℂ A] (n : ℕ) (w : ℕ → A) :
    (∑ j ∈ Finset.range (n+1), (n.choose j : ℂ) • (w (j+1) + w j)) =
      ∑ j ∈ Finset.range (n+2), ((n+1).choose j : ℂ) • w j := by
  simp only [smul_add, Finset.sum_add_distrib]
  rw [Finset.sum_range_succ (fun j => (n.choose j : ℂ) • w (j+1)) n,
    Finset.sum_range_succ' (fun j => (n.choose j : ℂ) • w j) n,
    Finset.sum_range_succ (fun j => ((n+1).choose j : ℂ) • w j) (n+1),
    Finset.sum_range_succ' (fun j => ((n+1).choose j : ℂ) • w j) n]
  have h : ∀ j, ((n+1).choose (j+1) : ℂ) = (n.choose j : ℂ) + n.choose (j+1) :=
    fun j => by rw [Nat.choose_succ_succ, Nat.cast_add]
  simp only [h, Nat.choose_self, Nat.choose_zero_right, Nat.cast_one, one_smul,
    add_smul, Finset.sum_add_distrib]
  ac_rfl

variable (E : Set ℝ)

theorem pair_sum {s : Finset ℕ} {u v : ℕ → C(E,ℂ)}
    (h : ∀ i ∈ s, Pair E (u i) (v i)) :
    Pair E (∑ i ∈ s, u i) (∑ i ∈ s, v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using pair_zero E
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact pair_add E (h i (Finset.mem_insert_self _ _))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

variable [CompactSpace E] (m : ℕ)

def leibniz (n : ℕ) (u v : Jet E m) : C(E,ℂ) :=
  ∑ j ∈ Finset.range (n+1), (n.choose j : ℂ) •
    (component E m j u * component E m (n-j) v)

theorem pair_leibniz (u v : Jet E m) {n : ℕ} (hn : n < m) :
    Pair E (leibniz E m n u v) (leibniz E m (n+1) u v) := by
  let w := fun j => component E m j u * component E m (n+1-j) v
  have he : leibniz E m (n+1) u v =
      ∑ j ∈ Finset.range (n+1), (n.choose j : ℂ) • (w (j+1) + w j) :=
    (pascal_sum n w).symm
  rw [he, leibniz]
  refine pair_sum E ?_
  intro j hj
  have hj' := Finset.mem_range.mp hj
  apply pair_smul
  unfold w
  rw [Nat.add_sub_add_right, show n+1-j = n-j+1 by omega]
  exact pair_mul E (pair_component E m u (by omega : j < m))
    (pair_component E m v (by omega : n-j < m))

/-- The derivative array of a product on E. -/
def prod (u v : Jet E m) : Jet E m :=
  ofPieces E m (fun i => leibniz E m i.val u v) (fun i => pair_leibniz E m u v i.isLt)

theorem coord_prod_def (i : Fin (m+1)) (u v : Jet E m) :
    coord E m i (prod E m u v) = leibniz E m i.val u v := rfl

theorem norm_leibniz_le (n : ℕ) (u v : Jet E m) :
    ‖leibniz E m n u v‖ ≤ 2^n * ‖u‖ * ‖v‖ := by
  have he : (2 : ℝ)^n = ∑ j ∈ Finset.range (n+1), (n.choose j : ℝ) := by
    rw [← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow, Nat.cast_ofNat]
  rw [he, Finset.sum_mul, Finset.sum_mul, leibniz]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
  intro j _
  rw [norm_smul, Complex.norm_natCast, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  exact (norm_mul_le _ _).trans (mul_le_mul (norm_component_le E m j u)
    (norm_component_le E m (n-j) v) (norm_nonneg _) (norm_nonneg _))

theorem norm_prod_le (u v : Jet E m) :
    ‖prod E m u v‖ ≤ (2^(m+1)-1) * ‖u‖ * ‖v‖ := by
  have he : (2 : ℝ)^(m+1)-1 = ∑ i : Fin (m+1), (2 : ℝ)^i.val := by
    rw [Fin.sum_univ_eq_sum_range (fun i => (2 : ℝ)^i), ← geom_sum_mul]
    norm_num
  rw [he, Finset.sum_mul, Finset.sum_mul, norm_eq_sum E m (prod E m u v)]
  exact Finset.sum_le_sum fun i _ => norm_leibniz_le E m i.val u v

/-- Bilinearity before the norm estimate is used. -/
def prodLinear : Jet E m →ₗ[ℂ] Jet E m →ₗ[ℂ] Jet E m :=
  LinearMap.mk₂ ℂ (prod E m)
    (by
      intro u v w
      apply ext E m
      intro i
      simp only [map_add, coord_prod_def, leibniz, add_mul, smul_add, Finset.sum_add_distrib])
    (by
      intro c u v
      apply ext E m
      intro i
      simp only [map_smul, coord_prod_def, leibniz, smul_mul_assoc, Finset.smul_sum]
      exact Finset.sum_congr rfl fun j _ => smul_comm _ _ _)
    (by
      intro u v w
      apply ext E m
      intro i
      simp only [map_add, coord_prod_def, leibniz, mul_add, smul_add, Finset.sum_add_distrib])
    (by
      intro c u v
      apply ext E m
      intro i
      simp only [map_smul, coord_prod_def, leibniz, mul_smul_comm, Finset.smul_sum]
      exact Finset.sum_congr rfl fun j _ => smul_comm _ _ _)

/-- The product used for Cᵐ(E)-valued source terms. -/
def prodCLM : Jet E m →L[ℂ] Jet E m →L[ℂ] Jet E m :=
  (prodLinear E m).mkContinuous₂ (2^(m+1)-1) (norm_prod_le E m)

theorem coord_prod (i : Fin (m+1)) (u v : Jet E m) :
    coord E m i (prodCLM E m u v) =
      ∑ j ∈ Finset.range (i.val+1), (i.val.choose j : ℂ) •
        (component E m j u * component E m (i.val-j) v) := rfl

theorem coord_zero_prod (u v : Jet E m) :
    coord E m 0 (prodCLM E m u v) = coord E m 0 u * coord E m 0 v := by
  rw [coord_prod]
  simp [component]


theorem coordCLM_zero_prod (y : E) (u v : Jet E m) :
    coordCLM E m 0 y (prodCLM E m u v) = coordCLM E m 0 y u * coordCLM E m 0 y v := by
  simp only [coordCLM_apply, coord_zero_prod]
  rfl

theorem norm_prodCLM_le (u v : Jet E m) :
    ‖prodCLM E m u v‖ ≤ (2^(m+1)-1) * ‖u‖ * ‖v‖ := norm_prod_le E m u v

/-- The multiplication law of §3.1 on the actual vertical profile
space with its sum norm. The scalar coefficient at every fixed y is
the explicit complex convolution. The Banach-valued coefficient gives
one simultaneous synthesis for all x, y and derivative coordinates. -/
theorem horizontal_product {f g : ℝ → Jet E m}
    (hf : Integrable f Mixed.mixed) (hg : Integrable g Mixed.mixed) :
    ∃ H : ℝ → Jet E m, Integrable H Mixed.mixed ∧
      (∀ x, StarProduct.synth Mixed.mixed H x =
        prodCLM E m (StarProduct.synth Mixed.mixed f x) (StarProduct.synth Mixed.mixed g x)) ∧
      ((fun k => ENNReal.ofReal ‖H k‖) ≤ᵐ[Mixed.mixed] Wiener.star Mixed.mixed
        (fun k => ENNReal.ofReal ((2^(m+1)-1) * ‖f k‖)) (fun k => ENNReal.ofReal ‖g k‖)) ∧
      (∀ y : E, (fun k => coordCLM E m 0 y (H k)) =ᵐ[Mixed.mixed]
        ComplexStar.complexStar (fun k => coordCLM E m 0 y (f k))
          (fun k => coordCLM E m 0 y (g k))) := by
  obtain ⟨H,hH,he,hp⟩ := StarProduct.product Wiener.mixed_conv_ac (prodCLM E m) hf hg
  refine ⟨H,hH,he,?_,?_⟩
  · refine hp (normSeminorm ℝ (Jet E m)) continuous_norm _ _
      (hf.norm.const_mul _).aemeasurable.ennreal_ofReal hg.norm.aemeasurable.ennreal_ofReal ?_
    refine ae_of_all _ fun z => ?_
    have h : 0 ≤ (2:ℝ)^(m+1)-1 :=
      sub_nonneg.mpr (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))
    rw [← ENNReal.ofReal_mul (mul_nonneg h (norm_nonneg _))]
    exact ENNReal.ofReal_le_ofReal (norm_prodCLM_le E m (f z.1) (g z.2))
  · intro y
    exact StarProduct.eval_product (prodCLM E m) _ _ _ (coordCLM_zero_prod E m y) hf hg hH he

end GsqgSingular.Horizontal.VerticalJet

/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.YoungStripLateJoined
public import GsqgSingular.YoungStripLateConsistency
public import GsqgSingular.YoungStripLateParity

@[expose] public section

/-!
# Real graphs under finite superposition and changes of time window
-/

noncomputable section
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 700000
open Set
open scoped ENNReal
namespace GsqgSingular.YoungStrip
open Horizontal Horizontal.VerticalJet

open Horizontal.Capped
open LateGraph (Moving)
open scoped ComplexConjugate

namespace Late

variable {ε α C H l D T : ℝ} {m : ℕ}

section
variable {Y : Type*} [TopologicalSpace Y] [CompactSpace Y]
    {G : Grid} {K : ℝ≥0∞} {W : Weights Y}
    {u v : Space G K W (domain ε) m}

theorem continuous_atom (s : Y) (y : domain ε) (j : ℤ) :
    Continuous (fun u : Space G K W (domain ε) m => atom u s y j) :=
  (coordCLM (domain ε) m 0 y).continuous.comp
    ((atIndex G K W (domain ε) m j).continuous.eval continuous_const)

theorem closed_hermitian : IsClosed {u : Space G K W (domain ε) m | Hermitian u} := by
  simp only [hermitian_iff,ofPred_forall]
  refine isClosed_iInter fun s => isClosed_iInter fun y => isClosed_iInter fun j => ?_
  exact isClosed_eq (continuous_atom s y (-j))
    (Complex.continuous_conj.comp (continuous_atom s y j))

theorem closed_signed (c : ℂ) :
    IsClosed {u : Space G K W (domain ε) m | Signed c u} := by
  simp only [Signed,ofPred_forall]
  refine isClosed_iInter fun s => isClosed_iInter fun y => isClosed_iInter fun j => ?_
  exact isClosed_eq (continuous_atom s (flip y) (-j))
    (continuous_const.mul (continuous_atom s y j))

theorem closed_symmetry (c : ℂ) :
    IsClosed {u : Space G K W (domain ε) m | Hermitian u ∧ Signed c u} :=
  closed_hermitian.inter (closed_signed c)

theorem atom_zero (s : Y) (y : domain ε) (j : ℤ) :
    atom (0 : Space G K W (domain ε) m) s y j = 0 := by
  have h : coeff (0 : Space G K W (domain ε) m) j = 0 :=
    map_zero (atIndex G K W (domain ε) m j)
  rw [atom,h,zero_apply,map_zero]

theorem atom_add (u v : Space G K W (domain ε) m) (s : Y) (y : domain ε) (j : ℤ) :
    atom (u+v) s y j = atom u s y j + atom v s y j := by
  simp only [atom,coeff_add,add_apply,map_add]

theorem atom_sub (u v : Space G K W (domain ε) m) (s : Y) (y : domain ε) (j : ℤ) :
    atom (u-v) s y j = atom u s y j - atom v s y j := by
  simp only [atom,coeff_sub,sub_apply,map_sub]

theorem atom_smul (c : ℂ) (u : Space G K W (domain ε) m) (s : Y) (y : domain ε) (j : ℤ) :
    atom (c • u) s y j = c * atom u s y j := by
  simp only [atom,coeff_smul,smul_apply,map_smul,smul_eq_mul]

theorem hermitian_zero : Hermitian (0 : Space G K W (domain ε) m) :=
  (hermitian_iff _).mpr fun _ _ _ => by rw [atom_zero,atom_zero,map_zero]

theorem hermitian_add (hu : Hermitian u) (hv : Hermitian v) : Hermitian (u+v) :=
  (hermitian_iff _).mpr fun s y j => by
    rw [atom_add,atom_add,(hermitian_iff _).mp hu,(hermitian_iff _).mp hv,map_add]

theorem hermitian_sub (hu : Hermitian u) (hv : Hermitian v) : Hermitian (u-v) :=
  (hermitian_iff _).mpr fun s y j => by
    rw [atom_sub,atom_sub,(hermitian_iff _).mp hu,(hermitian_iff _).mp hv,map_sub]

theorem hermitian_neg (hu : Hermitian u) : Hermitian (-u) := by
  simpa only [zero_sub] using hermitian_sub hermitian_zero hu

theorem hermitian_real_smul (c : ℝ) (hu : Hermitian u) : Hermitian ((c:ℂ) • u) :=
  (hermitian_iff _).mpr fun s y j => by
    rw [atom_smul,atom_smul,(hermitian_iff _).mp hu,map_mul,Complex.conj_ofReal]


theorem hermitian_sum {I : Type*} (s : Finset I) (f : I → Space G K W (domain ε) m)
    (h : ∀ i ∈ s, Hermitian (f i)) : Hermitian (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact hermitian_zero
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact hermitian_add (h i (Finset.mem_insert_self ..))
      (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

theorem hermitian_clock (σ : C(Y,ℂ)) (hr : ∀ s, conj (σ s) = σ s) (hu : Hermitian u) :
    Hermitian ((clock G K W (domain ε) m σ).map u) := by
  have he (s : Y) (y : domain ε) (j : ℤ) :
      atom ((clock G K W (domain ε) m σ).map u) s y j = σ s * atom u s y j := by
    rw [atom,clock_coeff,map_smul,smul_eq_mul]
    rfl
  exact (hermitian_iff _).mpr fun s y j => by
    rw [he,he,(hermitian_iff _).mp hu,map_mul,hr]

theorem hermitian_project (A : Set ℤ) (ha : ∀ j, -j ∈ A ↔ j ∈ A) (hu : Hermitian u) :
    Hermitian ((project G K W A).map (domain ε) m u) := by
  refine (hermitian_iff _).mpr fun s y j => ?_
  by_cases hj : j ∈ A
  · simp only [atom,project_coeff,Set.indicator_of_mem hj,Set.indicator_of_mem ((ha j).mpr hj)]
    exact (hermitian_iff _).mp hu s y j
  · simp only [atom,project_coeff,Set.indicator_of_notMem hj,
      Set.indicator_of_notMem (mt (ha j).mp hj),zero_apply,map_zero]

theorem field_signed {c : ℝ} (hu : Hermitian u) (hs : Signed c u)
    (s : Y) (x : ℝ) (y : domain ε) :
    field u s (-x,-(y:ℝ)) = c * field u s (x,y) := by
  have he := hs.eval_eq s y x
  rw [eval_field hu,eval_field hu,← Complex.ofReal_mul] at he
  exact Complex.ofReal_injective he

theorem field_odd (hu : Hermitian u) (hs : Signed (-1) u)
    (s : Y) (x : ℝ) (y : domain ε) :
    field u s (-x,-(y:ℝ)) = -field u s (x,y) := by
  simpa only [neg_one_mul] using field_signed (c:=-1) hu (by simpa using hs) s x y

theorem field_even (hu : Hermitian u) (hs : Signed 1 u)
    (s : Y) (x : ℝ) (y : domain ε) :
    field u s (-x,-(y:ℝ)) = field u s (x,y) := by
  simpa only [one_mul] using field_signed (c:=1) hu (by simpa using hs) s x y

theorem field_add (hu : Hermitian u) (hv : Hermitian v) (s : Y) (x : ℝ) (y : domain ε) :
    field (u+v) s (x,y) = field u s (x,y) + field v s (x,y) := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_add,← eval_field (hermitian_add hu hv),← eval_field hu,← eval_field hv,map_add]

theorem field_sub (hu : Hermitian u) (hv : Hermitian v) (s : Y) (x : ℝ) (y : domain ε) :
    field (u-v) s (x,y) = field u s (x,y) - field v s (x,y) := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sub,← eval_field (hermitian_sub hu hv),← eval_field hu,← eval_field hv,map_sub]

end

namespace MovingEstimates

variable {X : Type*} [TopologicalSpace X] {P : Moving}
    {a : X → Path} {τ : X → P.Time → Icc 0 T} {L U : X → P.Time → ℝ}
    {g : X → Graph P.W ε C H l m → Graph P.W ε C H l m}
    (h : MovingEstimates P ε α C H l D m a τ L U g)
    {x v u : Graph P.W ε C H l m}

include h
theorem real_three (z : X) (hu : ‖plain P.W ε C H l m (x+v+u)‖ ≤ 1/32)
    (hx : Hermitian x) (hv : Hermitian v) (hr : Hermitian u) : Hermitian (g z (x+v+u)) :=
  h.real z hu (hermitian_add (hermitian_add hx hv) hr)

end MovingEstimates
end Late
end GsqgSingular.YoungStrip


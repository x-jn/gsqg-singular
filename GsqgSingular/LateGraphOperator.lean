/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.LateGraphShear

@[expose] public section

/-!
# The concrete order-one graph operators

The signed profile and the planar Green coefficient determine the
full and truncated operators. For the former, multiplication by iλk
agrees on every jet with the generator in the graph ODE.
-/

noncomputable section
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 650000
open Set
open scoped ENNReal
namespace GsqgSingular.LateGraph.Moving.Stretch
open Horizontal Horizontal.VerticalJet Horizontal.Capped
open Propagator (StripProfile signedProfile)

variable {P : Moving} {ε d α Q : ℝ} {m : ℕ}
  {φ : ℝ → ℝ} {χ : ℝ → ℝ} (S : Stretch P)
  (w : StripProfile α ε φ) (hm : 0 < m)
  (hp : GraphKernel.ProfileJet ε m (signedProfile φ) Q) (B : C(P.Time,ℝ))

def data : KernelData ε m where
  α := α
  c := GraphKernel.greenConstant α
  Q := Q
  χ := fun _ => 1
  q := signedProfile φ
  ha := w.lower
  hb := w.upper
  hc := (GraphKernel.greenConstant_pos w.lower w.upper).le
  small := w.width
  upper := w.thin
  order := hm
  cutoff := measurable_const
  bound := by simp
  weight := hp

def full : Diagonal P (domain ε) m :=
  S.operator (data w hm hp).full (shear w m B)

def truncated (h : GraphKernel.Window χ) (d : ℝ) : Diagonal P (domain ε) m :=
  S.operator (finiteKernel (data w hm hp) h d) (shear w m B)

/-- The scalar majorant uses only the exponent, normalization and
profile bound. Project to those data before comparing the operators. -/
theorem same_kernel_cost (D : KernelData ε m) (h : GraphKernel.Window χ) (d : ℝ) :
    (finiteKernel D h d).cost = D.full.cost :=
  (show (finiteKernel D h d).cost = D.cost from rfl).trans
    (show D.cost = D.full.cost from rfl)

theorem operator_same_cost (D : KernelData ε m) (b : Path P ε m)
    (h : GraphKernel.Window χ) (d : ℝ) :
    (S.operator (finiteKernel D h d) b).cost = (S.operator D.full b).cost :=
  (S.operator_cost (finiteKernel D h d) b).trans
    ((congrArg (fun x => S.oneCost m x + (2^(m+1)-1) * ‖b‖) (same_kernel_cost D h d)).trans
      (S.operator_cost D.full b).symm)

theorem same_cost (h : GraphKernel.Window χ) (d : ℝ) :
    (S.truncated w hm hp B h d).cost = (S.full w hm hp B).cost :=
  S.operator_same_cost (data w hm hp) (shear w m B) h d

theorem cost_bound :
    (S.full w hm hp B).cost ≤ S.oneCost m (data w hm hp).cost +
      (2^(m+1)-1) * (‖B‖ * ‖w.heightJet m‖) :=
  add_le_add le_rfl (mul_le_mul_of_nonneg_left (shear_norm w m B)
    (sub_nonneg.mpr (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := m+1))))

theorem kernel_frozen (k : ℝ) (u : Path P ε m) (t : P.Time) (y : domain ε) :
    coord _ m 0 ((S.kernel (data w hm hp).full).atMode k u t) y =
      GraphKernel.frozen α φ (S.lam t * k) (value 0 (u t)) y := by
  rw [S.kernel_at]
  have he := ((data w hm hp).full.tuple (S.pos t).le (fun _ : Fin 1 => k)
    (fun _ => u t)).output_apply y
  exact he.trans (GraphKernel.linear_multiplier w.lower w.upper w.bump w.thin y.property
    (S.lam t) (fun _ : Fin 1 => k) (fun _ => value 0 (u t))
    (GraphKernel.value_measurable _ _) (fun _ => value_le _ _ _)).2

theorem full_apply (k : ℝ) (u : Path P ε m) (t : P.Time) (y : domain ε) :
    coord _ m 0 ((S.full w hm hp B).atMode k u t) y =
      GraphKernel.frozen α φ (S.lam t * k) (value 0 (u t)) y -
        ((B t * y:ℝ):ℂ) * value 0 (u t) y := by
  have hu : value 0 (u t) y = coord _ m 0 (u t) y := by
    rw [value,Compactness.rep_of_mem _ y.property,component_eq _ _ (Nat.zero_le m)]
    rfl
  rw [full,S.operator_at,map_sub,sub_apply,S.kernel_frozen,coord_zero_prod,mul_apply,
    shear_apply,hu]

theorem generator (k : ℝ) (u : Path P ε m) (t : P.Time) :
    symbol (S.lam t * k) • (S.full w hm hp B).atMode k u t =
      w.generatorCLM m (S.lam t * k) (B t) (u t) := by
  obtain ⟨hl,hd⟩ := domain_geometry w.width w.thin
  apply coord_zero_injective _ m hl hd
  refine ContinuousMap.ext fun y => ?_
  rw [map_smul,smul_apply,S.full_apply,smul_eq_mul,w.generatorCLM_apply,
    GraphKernel.generator,symbol,mul_sub,← mul_assoc]

end GsqgSingular.LateGraph.Moving.Stretch

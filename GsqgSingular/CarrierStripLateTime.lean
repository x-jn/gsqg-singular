/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.CarrierStripLatePaths
public import GsqgSingular.CarrierStripPrimitive
public import GsqgSingular.GraphLevelLatticeEvolution

@[expose] public section

/-!
# Evolution of the actual moving-lattice carrier

All lattice indices are included. In particular the time derivative of
the primitive is fixed even in the zero harmonic.
-/

noncomputable section

namespace GsqgSingular.Carrier.Lift
open Set MeasureTheory Horizontal Horizontal.VerticalJet Horizontal.Weights
open Horizontal.KernelData (Strip)
open scoped ENNReal ComplexConjugate
open LateGraph Propagator
open GraphLevel.Lattice (Evolves)
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 800000

set_option synthInstance.maxSize 512
set_option maxHeartbeats 1200000

variable {α ε ω μ b t : ℝ} {m n p d : ℕ} {K : ℝ} {G : Capped.Grid}
    {Z U : Coeff} {φ : ℝ → ℝ} {f : ℝ → ℂ}

theorem rate_profile {r : ℝ → ℝ} (hr : HasDerivAt r (b*r t) t)
    (d : ℕ) (l y : ℝ) (v : ℂ)
    (he : ∀ j ∈ Finset.Icc 1 d, ∀ k : ℤ, l = (k:ℝ) →
      ((j*b:ℝ):ℂ) * Z j k y = v * U j k y) :
    HasDerivAt (fun s => profile Z (r s) d l y) (v * profile U (r t) d l y) t := by
  unfold profile
  rw [Finset.mul_sum]
  apply HasDerivAt.fun_sum
  intro j hj
  unfold harmonic
  rw [Finset.mul_sum]
  apply HasDerivAt.fun_sum
  intro k _
  by_cases h : l = (k:ℝ)
  · simp only [h,↓reduceIte]
    have hd : HasDerivAt (fun s => (r s:ℂ)^j) ((r t:ℂ)^j * ((j*b:ℝ):ℂ)) t := by
      refine (hr.ofReal_comp.fun_pow j).congr_deriv ?_
      have hu : (r t:ℂ)^j = (r t:ℂ)^(j-1) * (r t:ℂ) := by
        rw [← pow_succ,Nat.sub_add_cancel (Finset.mem_Icc.mp hj).1]
      rw [hu]
      push_cast
      ring
    refine (hd.mul_const _).congr_deriv ?_
    rw [mul_assoc,he j hj k h,mul_left_comm]
  · simp only [h,↓reduceIte,mul_zero]
    exact hasDerivAt_const t (0:ℂ)

namespace Allowance
variable (P : LateGraph.Moving)

theorem radial_rate (t : ℝ) : HasDerivAt P.r (P.h*P.r t) t := by
  refine ((((hasDerivAt_id' t).const_mul P.h).exp.const_mul P.r₀)).congr_deriv ?_
  unfold LateGraph.Moving.r amplitude
  ring

theorem evolves_form (G : Capped.Grid) (K : ℝ) (m : ℕ) (hZ : ∀ j k, Regular ε (Z j k))
    (d : ℕ) (U : Coeff) (v : ℝ → ℂ) (F : P.Paths G K (domain ε) n)
    (he : ∀ j ∈ Finset.Icc 1 d, ∀ (k : ℤ) (y : domain ε),
      ((j*P.h:ℝ):ℂ) * Z j k y = v k * U j k y)
    (hF : ∀ (i : ℤ) (s : P.Time) (y : domain ε),
      value 0 (Capped.coeff F i s) y = v (G.freq i) * profile U (P.r s) d (G.freq i) y) :
    Evolves (seriesPath P G K m hZ d) F := by
  intro i s y
  have hd := rate_profile (Z := Z) (U := U) (radial_rate P s) d (G.freq i) y (v (G.freq i))
    (fun j hj k hk => by rw [hk]; exact he j hj k y)
  rw [← value_inside _ y.property,hF i s y]
  refine hd.hasDerivWithinAt.congr_of_mem ?_ s.property
  intro a ha
  rw [WeightedStep.extend_on _ ha]
  let t : P.Time := ⟨a,ha⟩
  change coord (domain ε) m 0 (Capped.coeff (seriesPath P G K m hZ d) i t) y = _
  rw [← value_inside _ y.property,seriesPath,lattice_entry]
  rfl


theorem dx_value (hn : n+1 ≤ m) (u : P.Paths G K (domain ε) m)
    (i : ℤ) (s : P.Time) (y : domain ε) :
    value 0 (Capped.coeff (GraphLevel.Lattice.dx hn u) i s) y =
      Complex.I * (G.freq i:ℂ) * value 0 (Capped.coeff u i s) y := by
  rw [GraphLevel.Lattice.dx_coeff hn u i s,show P.W.ω s = 1 from rfl,one_mul,
    value_inside _ y.property,value_inside _ y.property,map_smul,smul_apply,coord_derivativeCLM]
  rfl

theorem evolves_series (G : Capped.Grid) (K : ℝ) (hn : n+1 ≤ m)
    (s : Solution α ε ω μ φ f p Z) (H : Region α ε ω φ)
    (hh : P.h = ω*μ) (hd : d ≤ p) :
    Evolves (seriesPath P G K m s.regular d)
      (GraphLevel.Lattice.dx hn ((ω:ℂ) • seriesPath P G K m (s.bundle_regular H) d)) := by
  apply evolves_form P G K m s.regular d (bundle α ε ω φ p Z)
    (fun l => (ω:ℂ)*(Complex.I * (l:ℂ)))
  · intro j hj k y
    obtain ⟨hj,hj'⟩ := Finset.mem_Icc.mp hj
    rw [hh,s.coefficient_identity H (Finset.mem_Icc.mpr ⟨hj,hj'.trans hd⟩) k y.property,
      dx,Complex.ofReal_intCast,mul_assoc (ω:ℂ)]
  · intro i t y
    rw [dx_value P,Capped.coeff_smul,smul_apply,value_smul,Pi.smul_apply,smul_eq_mul,
      seriesPath,lattice_entry]
    change Complex.I * (G.freq i:ℂ) *
        ((ω:ℂ) * profile (bundle α ε ω φ p Z) (P.r t) d (G.freq i) y) = _
    ring

theorem evolves_tail (G : Capped.Grid) (K : ℝ) (hn : n+1 ≤ m)
    (s : Solution α ε ω μ φ f p Z) (H : Region α ε ω φ)
    (hh : P.h = ω*μ) (hp : 1 ≤ p) :
    Evolves (tailPath P G K m s.regular p)
      (GraphLevel.Lattice.dx hn ((ω:ℂ) • tailPath P G K m (s.bundle_regular H) p)) := by
  rw [tailPath,tailPath,rest,rest,smul_sub,map_sub]
  exact (evolves_series P G K hn s H hh le_rfl).sub (evolves_series P G K hn s H hh hp)

theorem evolves_primitive (G : Capped.Grid) (K : ℝ) (m : ℕ)
    (s : Solution α ε ω μ φ f p Z) (H : Region α ε ω φ)
    (hh : P.h = ω*μ) (hω : 0 < ω) (hμ : 0 < μ) (d : ℕ) :
    Evolves (seriesPath P G K m (s.prim_regular H) d)
      ((ω:ℂ) • seriesPath P G K m (s.bundle_regular H) d) := by
  apply evolves_form P G K m (s.prim_regular H) d (bundle α ε ω φ p Z) (fun _ => (ω:ℂ))
  · intro j hj k y
    rw [hh,primitive_rate hω hμ (Finset.mem_Icc.mp hj).1]
  · intro i t y
    rw [Capped.coeff_smul,smul_apply,value_smul,Pi.smul_apply,smul_eq_mul,
      seriesPath,lattice_entry]
    rfl

theorem evolves_primitive_tail (G : Capped.Grid) (K : ℝ) (m : ℕ)
    (s : Solution α ε ω μ φ f p Z) (H : Region α ε ω φ)
    (hh : P.h = ω*μ) (hω : 0 < ω) (hμ : 0 < μ) :
    Evolves (tailPath P G K m (s.prim_regular H) p)
      ((ω:ℂ) • tailPath P G K m (s.bundle_regular H) p) := by
  rw [tailPath,tailPath,rest,rest,smul_sub]
  exact (evolves_primitive P G K m s H hh hω hμ p).sub
    (evolves_primitive P G K m s H hh hω hμ 1)


theorem dx_primitive (G : Capped.Grid) (K : ℝ) (hn : n+1 ≤ m)
    (s : Solution α ε ω μ φ f p Z) (H : Region α ε ω φ)
    (hω : 0 < ω) (hμ : 0 < μ) (hd : d ≤ p) :
    GraphLevel.Lattice.dx hn (seriesPath P G K m (s.prim_regular H) d) =
      seriesPath P G K n s.regular d := by
  obtain ⟨ha,hb⟩ := domain_geometry H.small H.upper
  refine Capped.ext fun i => ContinuousMap.ext fun t => ?_
  apply coord_zero_injective (domain ε) n ha hb
  apply ContinuousMap.ext
  intro y
  rw [← value_inside _ y.property,← value_inside _ y.property,dx_value P,
    seriesPath,seriesPath,lattice_entry,lattice_entry,mul_comm Complex.I]
  exact primitive_profile s H hω hμ hd _ _ _

theorem dx_primitive_tail (G : Capped.Grid) (K : ℝ) (hn : n+1 ≤ m)
    (s : Solution α ε ω μ φ f p Z) (H : Region α ε ω φ)
    (hω : 0 < ω) (hμ : 0 < μ) (hp : 1 ≤ p) :
    GraphLevel.Lattice.dx hn (tailPath P G K m (s.prim_regular H) p) =
      tailPath P G K n s.regular p := by
  change GraphLevel.Lattice.dx hn (seriesPath P G K m (s.prim_regular H) p -
    seriesPath P G K m (s.prim_regular H) 1) = _
  rw [map_sub,dx_primitive P G K hn s H hω hμ le_rfl,dx_primitive P G K hn s H hω hμ hp]
  rfl

end Allowance
end GsqgSingular.Carrier.Lift

/- Jianuo Xu, CC BY 4.0. -/
module

public import GsqgSingular.EarlyEnergyBalance
public import GsqgSingular.EarlyEnergyBootstrap

@[expose] public section

/-!
# Propagation from the terminal trace

At each interior time the scalar costs may depend on that time. They are
bounded above by three common constants after summing the jets. The
horizontal drift estimate is required only when the later C² norms of the
perturbation are at most one. This is the hypothesis used to recover the
vertical support margins from the characteristic equation.
-/

noncomputable section
open MeasureTheory Set
open scoped Real ContDiff
namespace GsqgSingular.EarlyEnergy
open GlobalEnergy (Word jet step axis indices SupBound)
open EarlyProfile (Spatial CompactSlab)

structure Evolution (c : Clock) (m : ℕ) (u v : Path) (b d A : ℝ) : Prop where
  order : 6 ≤ m
  radius : 1 ≤ d
  spatial : Spatial c.T (m+1) u
  src : Spatial c.T m v
  compact : CompactSlab c.T u
  deriv : ∀ s ∈ Icc 0 c.T, ∀ x, HasDerivWithinAt (fun r => u r x) (v s x) (Icc 0 c.T) s
  caps : ∀ t ∈ Icc 0 c.T, Caps m (c.p t) (c.h t) A

def Clock.logStep (c : Clock) (b d t : ℝ) (i : Bool) : Field :=
  fun x => slope b d (x.1/c.K t) * ((axis i).1/c.K t)

variable {c : Clock} {m : ℕ} {u v : Path} {b d A t L Z F δ : ℝ}

namespace Evolution
variable (e : Evolution c m u v b d A)

def slice (ht : t ∈ Icc 0 c.T) : Slice where
  m := m
  p := c.p t
  h := c.h t
  P := c.P
  N := c.N
  K := c.N*c.S
  A := A
  d := d
  Ω := c.weight b d t
  u := u t
  order := e.order
  scale := c.scale ht
  caps := e.caps _ ht
  weight := exponential_weight e.radius (c.K_low ht) b
  weightReg := exponential_reg _ _ _
  weightStep := exponential_step_bound e.radius (c.K_low ht) b
  regular := e.spatial.1 t ht
  compact := slab_compact e.compact ht

include e

theorem spatial_m : Spatial c.T m u :=
  ⟨fun r hr => (e.spatial.1 _ hr).of_le (by simp),
    fun i hi => e.spatial.2 _ (Nat.le_succ_of_le hi)⟩

theorem material (ht : t ∈ Icc 0 c.T) {a : Coeffs} {k : Costs}
    (hχ : a.χ = c.χ t) (hZ : 0 ≤ k.Z)
    (hz : ∀ x ∈ tsupport (u t), |a.V (u t) false x - 2*a.χ*x.1| ≤ k.Z) :
    Material (e.slice ht) a k (c.φt b d t) (c.logStep b d t) := by
  have hd := zero_lt_one.trans_le e.radius
  refine ⟨hZ, phaseTime_cont _ _ _ _, fun i =>
    ((slope_cont b d).comp (continuous_fst.div_const _)).mul continuous_const, ?_, ?_⟩
  · intro i x
    rw [step, one_smul]
    exact exponential_step _ _ _ x (axis i)
  · intro x hx
    have hv : |a.V (u t) false x - 2*c.χ t*x.1| ≤ k.Z := by rw [← hχ]; exact hz x hx
    have hh := exponential_material (b := b) hd (c.K_low ht) (c.dotK_le ht) x
      (a.V (u t) false x, a.V (u t) true x) hv
    change -(k.Z/d) ≤ c.φt b d t x + a.V (u t) false x * c.logStep b d t false x +
      a.V (u t) true x * c.logStep b d t true x
    refine hh.trans_eq ?_
    simp only [Clock.φt, Clock.logStep, axis]
    ring

/-- A pointwise estimate at one interior time. -/
theorem half_bound (ht : t ∈ Icc 0 c.T) (w : Word) (hw : w.length ≤ m)
    {a : Coeffs} {k : Costs} (ha : Good (e.slice ht) a k) (hχ : a.χ = c.χ t)
    (hv : v t = a.rhs (u t)) (hZ : 0 ≤ k.Z)
    (hz : ∀ x ∈ tsupport (u t), |a.V (u t) false x - 2*a.χ*x.1| ≤ k.Z) :
    -c.halfRate b d u v w t ≤
      ((k.linear m c.P c.N (c.N*c.S) d a.shear a.ν +
        k.quadratic m a.ν A * (e.slice ht).E) * (e.slice ht).E +
          k.forcing A) * (e.slice ht).E := by
  have h := ha.balance (e.material ht hχ hZ hz) (w := w) hw (c.gain₀ ht)
  rw [Slice.test_diag, hχ] at h
  unfold Clock.halfRate
  rw [hv]
  exact h

theorem slope (ht : t ∈ Ioo 0 c.T) {a : Coeffs} {k : Costs}
    (ha : Good (e.slice (Ioo_subset_Icc_self ht)) a k) (hχ : a.χ = c.χ t)
    (hv : v t = a.rhs (u t)) (hZ : 0 ≤ k.Z)
    (hz : ∀ x ∈ tsupport (u t), |a.V (u t) false x - 2*a.χ*x.1| ≤ k.Z)
    (hL : modes m * k.linear m c.P c.N (c.N*c.S) d a.shear a.ν ≤ L)
    (hQ : modes m * k.quadratic m a.ν A ≤ Z)
    (hF : modes m * k.forcing A ≤ F) :
    ∃ D, HasDerivAt (c.square b d m u) D t ∧
      -D ≤ 2 * ((L + Z * √(c.square b d m u t)) * √(c.square b d m u t) + F) *
        √(c.square b d m u t) := by
  have ht' := Ioo_subset_Icc_self ht
  let E := (e.slice ht').E
  have hE : 0 ≤ E := (e.slice ht').E₀
  let ℓ := k.linear m c.P c.N (c.N*c.S) d a.shear a.ν
  let q := k.quadratic m a.ν A
  let f := k.forcing A
  have hsum : (∑ w ∈ indices m, -c.halfRate b d u v w t) ≤
      ∑ _ ∈ indices m, ((ℓ + q * E) * E + f) * E :=
    Finset.sum_le_sum fun w hw =>
      e.half_bound ht' w (GlobalEnergy.indices_length hw) ha hχ hv hZ hz
  rw [Finset.sum_neg_distrib, Finset.sum_const, nsmul_eq_mul] at hsum
  refine ⟨_, c.square_deriv e.spatial_m e.src e.compact e.deriv ht b d, ?_⟩
  rw [← mul_neg]
  refine (mul_le_mul_of_nonneg_left hsum zero_le_two).trans ?_
  change 2 * (modes m * (((ℓ + q * E) * E + f) * E)) ≤ 2 * ((L+Z*E)*E + F) * E
  have h₁ : modes m * ℓ ≤ L := hL
  have h₂ : modes m * q ≤ Z := hQ
  have h₃ : modes m * f ≤ F := hF
  linarith only [mul_le_mul_of_nonneg_right h₁ (sq_nonneg E),
    mul_le_mul_of_nonneg_right h₂ (pow_nonneg hE 3),
    mul_le_mul_of_nonneg_right h₃ hE]

theorem small_of_size (ht : t ∈ Icc 0 c.T) (hδ : 4*A*δ ≤ 1)
    (hsize : √(c.square b d m u t) < 2*δ) : SupBound 1 2 (u t) 1 := by
  have hE : (e.slice ht).E ≤ 2*δ := hsize.le
  have hA : 0 < A := (e.caps t ht).pos
  have hm := e.order
  intro w hw x
  have hw' : w.length + 2 ≤ (e.slice ht).m := by
    change _ ≤ m
    omega
  refine ((e.slice ht).sup hw' x).trans ?_
  change 2 * (A * (e.slice ht).E) ≤ 1
  linarith only [hδ, mul_le_mul_of_nonneg_left hE hA.le]

theorem propagate (hL : 0 ≤ L) (hZ : 0 ≤ Z) (hF : 0 ≤ F)
    (hb : 0 < δ) (hδ : 4*A*δ ≤ 1)
    (h₁ : c.T * L ≤ 1/8) (h₂ : c.T * Z * δ ≤ 1/32) (h₃ : c.T * F ≤ δ/4)
    (hT : c.square b d m u c.T ≤ δ^2)
    (h : ∀ t, ∀ ht : t ∈ Ioo 0 c.T, (∀ r ∈ Icc t c.T, SupBound 1 2 (u r) 1) →
      ∃ a k, Good (e.slice (Ioo_subset_Icc_self ht)) a k ∧
      a.χ = c.χ t ∧ v t = a.rhs (u t) ∧ 0 ≤ k.Z ∧
      (∀ x ∈ tsupport (u t), |a.V (u t) false x - 2*a.χ*x.1| ≤ k.Z) ∧
      modes m * k.linear m c.P c.N (c.N*c.S) d a.shear a.ν ≤ L ∧
      modes m * k.quadratic m a.ν A ≤ Z ∧ modes m * k.forcing A ≤ F) :
    ∀ t ∈ Icc 0 c.T, √(c.square b d m u t) < 2*δ := by
  refine terminal_small (c.square_cont e.spatial_m e.compact b d) hb hL hZ hF hT
    (cap_budget hb h₁ h₂ h₃) ?_
  intro t ht hsmall
  have hs : ∀ r ∈ Icc t c.T, SupBound 1 2 (u r) 1 := fun r hr =>
    e.small_of_size (Icc_subset_Icc_left ht.1.le hr) hδ (hsmall r hr)
  obtain ⟨a,k,ha,hχ,hv,hk,hz,hℓ,hq,hf⟩ := h t ht hs
  exact e.slope ht ha hχ hv hk hz hℓ hq hf

theorem terminal {R B : ℝ} (hf : Localized m R B (u c.T)) (hR : R ≤ b)
    (h : modes m * (A^2 * (8*R*B^2)) ≤ δ^2) : c.square b d m u c.T ≤ δ^2 := by
  have ht := right_mem_Icc.mpr c.time
  exact (hf.trace
    (Ω := c.weight b d c.T)
    (fun z hz => exponential_one (zero_lt_one.trans_le e.radius) (c.K_low ht) z (hz.trans hR))
    (c.pos _ ht) (c.h_pos ht) (e.caps _ ht)).trans h

theorem ordinary (ht : t ∈ Icc 0 c.T) {i : ℕ} (hi : i ≤ m)
    (hsize : √(c.square b d m u t) < 2*δ) : sobolev i (u t) ≤ 2*A*δ := by
  have h := e.caps t ht
  have hw := (e.slice ht).weight
  have hE : (e.slice ht).E ≤ 2*δ := hsize.le
  have hh := remove_weights h (e.spatial.1 t ht) (slab_compact e.compact ht)
    (Nat.le_succ _) hw.cont hw.one hi
  exact hh.trans ((mul_le_mul_of_nonneg_left hE h.pos.le).trans_eq (by ring))

theorem tail (ht : t ∈ Icc 0 c.T) {R M : ℝ}
    (hsize : √(c.square b d m u t) < 2*δ) (hM : M ≤ (R/c.S-b)/d - 1)
    (w : Word) (hw : w.length + 2 ≤ m) (x : Point) (hx : R ≤ |x.1|) :
    Real.exp M * |jet 1 w (u t) x| ≤ 4*A*δ := by
  have ht' := c.K_low ht
  have hd := zero_lt_one.trans_le e.radius
  have hE : (e.slice ht).E ≤ 2*δ := hsize.le
  have hA := (e.caps t ht).pos
  have hh := ray_jet (e.caps t ht) (e.spatial.1 _ ht) (slab_compact e.compact ht)
    (Nat.le_succ _) ((e.slice ht).weight.cont) hw x (Real.exp_pos M).le
    (fun y hy => exponential_tail hd ht' (c.K_high ht) hM y (hx.trans hy))
  refine hh.trans ?_
  change 2 * (A * (e.slice ht).E) ≤ _
  linarith only [mul_le_mul_of_nonneg_left hE hA.le]

theorem boundary {R M : ℝ} (ht : t ∈ Icc 0 c.T) (hM : 0 ≤ M)
    (hδ : 4*A*δ ≤ 1) (hsize : √(c.square b d m u t) < 2*δ)
    (hR : 100000*M ≤ (R-2*d)/c.S/d - b/d - 1)
    (w : Word) (hw : w.length + 2 ≤ m) (x : Point) (hx : R-d ≤ |x.1|) :
    |jet 1 w (u t) x| ≤ Real.exp (-90000*M) := by
  have hd := e.radius
  have h' : 100000*M ≤ ((R-2*d)/c.S-b)/d - 1 := by
    rwa [sub_div ((R-2*d)/c.S) b]
  have hh := (e.tail ht hsize h' w hw x (by linarith only [hx,hd])).trans hδ
  have hp := Real.exp_pos (100000*M)
  apply le_of_mul_le_mul_left _ hp
  rw [← Real.exp_add]
  exact hh.trans (Real.one_le_exp (by linarith))

end Evolution

end GsqgSingular.EarlyEnergy

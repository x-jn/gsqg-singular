/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.StripLimitC1
public import GsqgSingular.PVCommutator

@[expose] public section

/-!
# Scale-sensitive estimates for a single strip

Two spatial derivatives suffice for the scalar and velocity Hölder bounds.
The derivative of the physical velocity is computed by Fourier uniqueness
and estimated with the compensated kernel at the strip width.
-/

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace GsqgSingular.StripLimit
open SmoothStability SmoothLimit Synthesis

variable {r M α β : ℝ} {f : Field}

/-- Every derivative through order m is bounded after multiplication by
the m-th power of the width, for m = 0, 1, 2 separately. -/
def ScaledC2 (f : Field) (r M : ℝ) : Prop :=
  ∀ m : ℕ, m ≤ 2 → ∀ w : List Bool, w.length ≤ m → ∀ x ∈ cell,
    r ^ m * |differential w f x| ≤ M

/-- Interpolation at the physical width. -/
theorem holder_of_scale {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {p : Point → Y} (hr : 0 < r) (hp : Differentiable ℝ p)
    (h₀ : ∀ x, ‖p x‖ ≤ M) (h₁ : ∀ x, ‖fderiv ℝ p x‖ ≤ 2 * M / r)
    (hβ : 0 ≤ β) (hβ' : β ≤ 1) (x y : Point) :
    dist (p x) (p y) ≤ 2 * M / r ^ β * dist x y ^ β := by
  have hM := (norm_nonneg _).trans (h₀ x)
  have hn : 0 ≤ 2 * M := by positivity
  have he : 2 * M / r ^ β * dist x y ^ β = 2 * M * (dist x y / r) ^ β := by
    rw [Real.div_rpow dist_nonneg hr.le]
    ring
  rw [he, dist_eq_norm]
  rcases le_total (dist x y) r with h|h
  · have ht := (convex_univ : Convex ℝ (univ : Set Point)).norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => hp z) (fun z _ => h₁ z) (mem_univ y) (mem_univ x)
    have hd : dist x y / r ≤ (dist x y / r) ^ β := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge'
        (div_nonneg dist_nonneg hr.le) ((div_le_one hr).mpr h) hβ hβ'
    rw [← dist_eq_norm x y] at ht
    exact ht.trans ((show 2 * M / r * dist x y = 2 * M * (dist x y / r) by ring).trans_le
      (mul_le_mul_of_nonneg_left hd hn))
  · exact (norm_sub_le _ _).trans (((add_le_add (h₀ x) (h₀ y)).trans_eq (two_mul _).symm).trans
      (le_mul_of_one_le_right hn (Real.one_le_rpow ((one_le_div hr).mpr h) hβ)))

theorem ScaledC2.on_lift (h : ScaledC2 f r M) (hf : SmoothPeriodic f)
    {m : ℕ} (hm : m ≤ 2) (w : List Bool) (hw : w.length ≤ m) (x : Point) :
    r ^ m * |differential w f x| ≤ M := by
  obtain ⟨y, hy, k, rfl⟩ := Quotient.exists_cell x
  rw [(differential_smooth w hf).2 y k]
  exact h _ hm w hw y hy

theorem ScaledC2.scalar (h : ScaledC2 f r M) (hf : SmoothPeriodic f)
    (hr : 0 < r) (w : List Bool) (hw : w.length ≤ 1) (x : Point) :
    ‖differential w f x‖ ≤ M / r := by
  rw [Real.norm_eq_abs, le_div_iff₀' hr]
  simpa only [pow_one] using h.on_lift hf (by decide : 1 ≤ 2) w hw x

private theorem next_scaled (h : ScaledC2 f r M) (hf : SmoothPeriodic f)
    (hr : 0 < r) (w : List Bool) (hw : w.length ≤ 1) (b : Bool) (x : Point) :
    r * |fderiv ℝ (differential w f) x (Spatial.dir b)| ≤ M / r := by
  have hd (p : Field) : differential (w ++ [b]) p =
      (fun y => fderiv ℝ (differential w p) y (Spatial.dir b)) := by
    clear hw
    induction w generalizing p with
    | nil => rfl
    | cons d w ih => exact ih _
  have hb := h.on_lift hf le_rfl (w ++ [b]) (by simpa using Nat.succ_le_succ hw) x
  rw [hd] at hb
  rw [le_div_iff₀' hr, ← mul_assoc, ← sq]
  exact hb

theorem ScaledC2.scalar_holder (h : ScaledC2 f r M) (hf : SmoothPeriodic f)
    (hr : 0 < r) (w : List Bool) (hw : w.length ≤ 1)
    (hβ : 0 ≤ β) (hβ' : β ≤ 1) (x y : Point) :
    dist (differential w f x) (differential w f y) ≤
      2 * (M / r) / r ^ β * dist x y ^ β := by
  have h₀ := h.scalar hf hr w hw
  have hn := (norm_nonneg _).trans (h₀ 0)
  exact holder_of_scale hr ((differential_smooth w hf).1.differentiable (by simp)) h₀
    (PV.fderiv_scale hr hn (next_scaled h hf hr w hw false) (next_scaled h hf hr w hw true))
    hβ hβ' x y

def pvConstant (α : ℝ) : ℝ := 12 / (α * (α - 1))

theorem pvConstant_pos (hα : 1 < α) : 0 < pvConstant α :=
  div_pos (by norm_num) (mul_pos (zero_lt_one.trans hα) (sub_pos.mpr hα))

theorem ScaledC2.velocity (h : ScaledC2 f r M) (hf : SmoothPeriodic f)
    (hr : 0 < r) (hα : 1 < α) (hu : α < 2) (x : Point) :
    ‖Synthesis.velocity α f x‖ ≤ pvConstant α * M * r ^ (1 - α) := by
  refine PV.velocity_linf_scale hα hu hr hf ?_ ?_ ?_ x
  · intro y
    simpa only [pow_zero, one_mul, differential] using
      h.on_lift hf (by decide : 0 ≤ 2) [] le_rfl y
  · intro y
    have hb := h.on_lift hf (by decide : 1 ≤ 2) [false] le_rfl y
    rw [pow_one] at hb
    exact hb
  · intro y
    have hb := h.on_lift hf (by decide : 1 ≤ 2) [true] le_rfl y
    rw [pow_one] at hb
    exact hb

/-- Differentiation of the singular multiplier follows from Fourier
uniqueness. Differentiating the uncompensated kernel is unnecessary. -/
theorem velocity_differential (hf : SmoothPeriodic f) (hu : α ≤ 2) (b : Bool) :
    (fun x => fderiv ℝ (Synthesis.velocity α f) x (Spatial.dir b)) =
      Synthesis.velocity α (differential [b] f) := by
  have h := velocity_smooth hu hf
  have hp := velocity_periodic α f
  have hg := differential_smooth [b] hf
  refine FourierUnique.velocity_unique
    ((h.continuous_fderiv (by simp)).clm_apply continuous_const)
    (velocity_smooth hu hg).continuous ?_ (velocity_periodic _ _)
    (Parseval.velocity_derivative (hf.1.of_le (by simp)) hf.2 (h.of_le (by simp))
      hp (velocity_law hu hf) (Spatial.dir b)) (velocity_law hu hg)
  intro x k
  dsimp only
  rw [Quotient.periodic_fderiv hp]

theorem ScaledC2.velocity_partial (h : ScaledC2 f r M) (hf : SmoothPeriodic f)
    (hr : 0 < r) (hα : 1 < α) (hu : α < 2) (b : Bool) (x : Point) :
    ‖fderiv ℝ (Synthesis.velocity α f) x (Spatial.dir b)‖ ≤
      pvConstant α * M * r ^ (1 - α) / r := by
  rw [show fderiv ℝ (Synthesis.velocity α f) x (Spatial.dir b) =
    Synthesis.velocity α (differential [b] f) x from congrFun (velocity_differential hf hu.le b) x]
  refine (PV.velocity_linf_scale hα hu hr (differential_smooth [b] hf)
    (A := M / r) (fun y => h.scalar hf hr [b] le_rfl y)
    (next_scaled h hf hr [b] le_rfl false) (next_scaled h hf hr [b] le_rfl true) x).trans_eq ?_
  rw [pvConstant]
  ring

theorem ScaledC2.velocity_holder (h : ScaledC2 f r M) (hf : SmoothPeriodic f)
    (hr : 0 < r) (hα : 1 < α) (hu : α < 2) (hβ : 0 ≤ β) (hβ' : β ≤ 1) (x y : Point) :
    dist (Synthesis.velocity α f x) (Synthesis.velocity α f y) ≤
      2 * (pvConstant α * M * r ^ (1 - α)) / r ^ β * dist x y ^ β := by
  have h₀ := h.velocity hf hr hα hu
  have hn := (norm_nonneg _).trans (h₀ 0)
  refine holder_of_scale hr ((velocity_smooth hu.le hf).differentiable (by simp))
    h₀ ?_ hβ hβ' x y
  intro z
  let L := fderiv ℝ (Synthesis.velocity α f) z
  apply ContinuousLinearMap.opNorm_le_bound L (by positivity)
  intro p
  have he : L p = p.1 • L (1,0) + p.2 • L (0,1) := by
    rw [← map_smul, ← map_smul, ← map_add]
    congr 1
    ext <;> simp
  rw [he]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul]
  exact (add_le_add (mul_le_mul (norm_fst_le p)
    (h.velocity_partial hf hr hα hu false z) (norm_nonneg _) (norm_nonneg _))
    (mul_le_mul (norm_snd_le p)
      (h.velocity_partial hf hr hα hu true z) (norm_nonneg _) (norm_nonneg _))).trans_eq (by ring)

/-- Common strip budget at a positive gain ε. -/
def cost (α ε a r M : ℝ) : ℝ := |a| * r ^ (-α) * M * r ^ ε

theorem scalar_cost (α β a M : ℝ) (hr : 0 < r) :
    cost α (α - 1 - β) a r M = |a| * ((M / r) / r ^ β) := by
  calc
    _ = |a| * M * (r ^ (-α) * r ^ (α - 1 - β)) := by unfold cost; ring
    _ = _ := by
      rw [← Real.rpow_add hr, show -α + (α - 1 - β) = 0 - 1 - β by ring,
        Real.rpow_sub hr, Real.rpow_sub hr, Real.rpow_zero, Real.rpow_one]
      ring

theorem velocity_cost (α β a M : ℝ) (hr : 0 < r) :
    cost α (1 - β) a r M = |a| * (M * r ^ (1 - α) / r ^ β) := by
  calc
    _ = |a| * M * (r ^ (-α) * r ^ (1 - β)) := by unfold cost; ring
    _ = _ := by
      rw [← Real.rpow_add hr, show -α + (1 - β) = 1 - α - β by ring, Real.rpow_sub hr]
      ring

end GsqgSingular.StripLimit

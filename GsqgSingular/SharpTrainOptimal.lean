/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.SharpTrainSpectrum
public import GsqgSingular.SharpSeries
public import GsqgSingular.Hamiltonian

@[expose] public section

/-!
# Collinear Fourier pairs and nonattainment of the sharp constant

The collinear part of the full product of the Wiener sum and Sobolev
energy contributes zero to the rate. Removing it gives a strict inequality
for every nonzero mean-zero solution. Both coefficients in the resulting
two-parameter estimate are determined by genuine smooth solutions.
-/

noncomputable section
open Set
namespace GsqgSingular.SharpTrain
open Galerkin

variable {α S t : ℝ} {f : Field} {θ : Path} {u : Velocity} {a : Coeff}

/-- Product of one summand from the Wiener control and one from the energy. -/
def mass (α : ℝ) (a : Coeff) (x y : Mode) : ℝ :=
  freq x ^ α * ‖a x‖ * (hsWeight 3 y * ‖a y‖^2)

def collinear (α : ℝ) (a : Coeff) (x y : Mode) : ℝ :=
  if wedge x y = 0 then mass α a x y else 0

/-- Sum over ordered collinear pairs, including opposite directions. -/
def defect (α : ℝ) (a : Coeff) : ℝ :=
  ∑' z : Mode × Mode, collinear α a z.1 z.2

private def transverse (α : ℝ) (a : Coeff) (x y : Mode) : ℝ :=
  if wedge x y = 0 then 0 else mass α a x y

private theorem mass_nonneg (α : ℝ) (a : Coeff) (x y : Mode) : 0 ≤ mass α a x y :=
  mul_nonneg (mul_nonneg (Real.rpow_nonneg (freq_nonneg _) _) (norm_nonneg _))
    (mul_nonneg (Triad.weight_nonneg _ _) (sq_nonneg _))

theorem collinear_le (α : ℝ) (a : Coeff) (x y : Mode) :
    0 ≤ collinear α a x y ∧ collinear α a x y ≤ mass α a x y := by
  unfold collinear
  split <;> simp [mass_nonneg]

private theorem transverse_nonneg (α : ℝ) (a : Coeff) (x y : Mode) :
    0 ≤ transverse α a x y := by
  unfold transverse
  split <;> simp [mass_nonneg]

theorem mass_sum (ha : 1 < α) (hu : α ≤ 2) (hm : Synthesis.Moments a) :
    HasSum (fun z : Mode × Mode => mass α a z.1 z.2) (control α a * hsEnergy 3 a) := by
  have hb := Rate.summable_control ha hu hm
  have hc := Rate.summable_hs 3 hm
  exact hb.hasSum.mul hc.hasSum (hb.mul_of_nonneg hc
    (fun x => mul_nonneg (Real.rpow_nonneg (freq_nonneg x) α) (norm_nonneg _))
    (fun y => mul_nonneg (Triad.weight_nonneg 3 y) (sq_nonneg _)))

theorem defect_sum (ha : 1 < α) (hu : α ≤ 2) (hm : Synthesis.Moments a) :
    HasSum (fun z : Mode × Mode => collinear α a z.1 z.2) (defect α a) :=
  ((mass_sum ha hu hm).summable.of_nonneg_of_le
    (fun z : Mode × Mode => (collinear_le α a z.1 z.2).1) (fun z : Mode × Mode => (collinear_le α a z.1 z.2).2)).hasSum

private theorem transverse_sum (ha : 1 < α) (hu : α ≤ 2) (hm : Synthesis.Moments a) :
    HasSum (fun z : Mode × Mode => transverse α a z.1 z.2)
      (control α a * hsEnergy 3 a - defect α a) := by
  refine ((mass_sum ha hu hm).sub (defect_sum ha hu hm)).congr_fun ?_
  intro z
  unfold transverse collinear
  split <;> simp

theorem defect_bounds (ha : 1 < α) (hu : α ≤ 2) (hm : Synthesis.Moments a) :
    0 ≤ defect α a ∧ defect α a ≤ control α a * hsEnergy 3 a :=
  ⟨HasSum.nonneg (fun z : Mode × Mode => (collinear_le α a z.1 z.2).1) (defect_sum ha hu hm),
   sub_nonneg.mp (HasSum.nonneg (fun z : Mode × Mode => transverse_nonneg α a z.1 z.2)
     (transverse_sum ha hu hm))⟩

private theorem transverse_bound (ha : 1 < α) (hu : α ≤ 2) (a : Coeff)
    {x y z : Mode} (h : x+y+z=0) :
    let F := transverse α a
    |cycle α 3 x y z| * ‖a x‖ * ‖a y‖ * ‖a z‖ ≤
      (3/2) * (F x y + F y x + F y z + F z y + F z x + F x z) := by
  dsimp only
  by_cases hw : wedge x y = 0
  · rw [cycle, hw, zero_mul, abs_zero, zero_mul, zero_mul, zero_mul]
    have h₀ := transverse_nonneg α a
    exact mul_nonneg (by norm_num) (add_nonneg (add_nonneg (add_nonneg
      (add_nonneg (add_nonneg (h₀ x y) (h₀ y x)) (h₀ y z)) (h₀ z y)) (h₀ z x)) (h₀ x z))
  have h' : y+z+x=0 := by rwa [add_comm _ x, ← add_assoc]
  have hyz : wedge y z ≠ 0 := by rwa [Triad.wedge_rot h]
  have hzx : wedge z x ≠ 0 := by rwa [Triad.wedge_rot h']
  have hyx : wedge y x ≠ 0 := by rw [wedge_swap]; exact neg_ne_zero.mpr hw
  have hzy : wedge z y ≠ 0 := by rw [wedge_swap]; exact neg_ne_zero.mpr hyz
  have hxz : wedge x z ≠ 0 := by rw [wedge_swap]; exact neg_ne_zero.mpr hzx
  refine (Cubic.cycle_bound_product ha hu a h).trans_eq ?_
  simp only [transverse, ite_eq_right hw, ite_eq_right hyx, ite_eq_right hyz,
    ite_eq_right hzy, ite_eq_right hzx, ite_eq_right hxz, mass]
  ring

/-- The sharp cubic estimate with the entire collinear part removed. -/
theorem refined (ha : 1 < α) (hu : α ≤ 2)
    (hm : Synthesis.Moments a) (hs : Synthesis.Symmetric a) :
    |energyRate α 3 a| ≤ 3 * (control α a * hsEnergy 3 a - defect α a) := by
  have H := (Rate.permute (F := fun x y _ => transverse α a x y)
    (transverse_sum ha hu hm)).mul_left ((3:ℝ)/2)
  rw [show (3:ℝ)/2 * (6 * (control α a * hsEnergy 3 a - defect α a)) =
    3 * (3 * (control α a * hsEnergy 3 a - defect α a)) by ring] at H
  apply le_of_mul_le_mul_left _ (by norm_num : (0:ℝ) < 3)
  rw [← abs_of_pos (by norm_num : (0:ℝ) < 3), ← abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 3),
    ← Real.norm_eq_abs]
  refine (Rate.hasSum_cycle hu 3 hm hs).norm_le_of_bounded H ?_
  rintro ⟨x,y⟩
  simp only [Real.norm_eq_abs, abs_mul]
  refine (mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (abs_nonneg _)).trans ?_
  rw [norm_mul, norm_mul, ← mul_assoc, ← mul_assoc]
  exact transverse_bound ha hu a (Rate.resonance x y)

/-- Every excited nonzero mode supplies a positive diagonal contribution. -/
theorem defect_pos_of_mode (ha : 1 < α) (hu : α ≤ 2) (hm : Synthesis.Moments a)
    {k : Mode} (hk : k ≠ 0) (hak : a k ≠ 0) : 0 < defect α a := by
  have hs := defect_sum ha hu hm
  have he := hs.summable.le_tsum (k,k) (fun z _ => (collinear_le α a z.1 z.2).1)
  rw [hs.tsum_eq] at he
  refine lt_of_lt_of_le ?_ he
  simp only [collinear, wedge_self, ite_true, mass]
  have hx := freq_pos hk
  have hw : 0 < hsWeight 3 k := by unfold hsWeight; positivity
  have hn := norm_pos_iff.mpr hak
  positivity

theorem defect_pos (ha : 1 < α) (hu : α ≤ 2) (hf : SmoothPeriodic f)
    (hp : 0 < hamiltonian α f) : 0 < defect α (fourier f) := by
  by_contra hn
  have hh (k : Mode) : 1/2 * (symbol α k * ‖fourier f k‖^2) = 0 := by
    by_cases hk : k = 0
    · simp [hk, symbol]
    have hz : fourier f k = 0 := by
      by_contra hne
      exact hn (defect_pos_of_mode ha hu (Synthesis.moments hf) hk hne)
    simp [hz]
  have h := (Hamiltonian.series hu hf).tsum_eq
  simp only [hh, tsum_zero] at h
  exact hp.ne h

theorem along (ha : 1 < α) (hu : α ≤ 2) (h : Solves α f S θ u) (ht : t ∈ Icc 0 S) :
    |derivWithin (fun s => hsEnergy 3 (fourier (θ s))) (Icc 0 S) t| ≤
      3 * ((wiener α (θ t)).toReal * hsEnergy 3 (fourier (θ t)) - defect α (fourier (θ t))) := by
  have hf := Lifetime.slice h ht
  rw [(h.hs_derivative 3 ht).derivWithin (uniqueDiffOn_Icc h.positive t ht),
    ← Wiener.tsum_eq ha hu hf]
  exact refined ha hu (Synthesis.moments hf) (Synthesis.fourier_symmetric _)

/-- Every nonzero mean-zero solution has a strict gap at every smooth time.
Positivity of the conserved Hamiltonian suffices to transport nontriviality. -/
theorem strict (ha : 1 < α) (hu : α ≤ 2) (hf : Datum f) (hn : f ≠ 0)
    (h : Solves α f S θ u) (ht : t ∈ Icc 0 S) :
    |derivWithin (fun s => hsEnergy 3 (fourier (θ s))) (Icc 0 S) t| <
      3 * (wiener α (θ t)).toReal * hsEnergy 3 (fourier (θ t)) := by
  have hp := Hamiltonian.positive hu hf.regular hf.mean_zero hn
  rw [← Hamiltonian.conserved hu h ht] at hp
  have hd := defect_pos ha hu (Lifetime.slice h ht) hp
  rw [mul_assoc]
  exact (along ha hu h ht).trans_lt (mul_lt_mul_of_pos_left (sub_lt_self _ hd) (by norm_num))

private theorem interior_bounds (ha : 1 < α) (hu : α ≤ 2)
    (h : Solves α f S θ u) (ht : t ∈ Ioo 0 S) :
    let D := defect α (fourier (θ t))
    let P := (wiener α (θ t)).toReal * hsEnergy 3 (fourier (θ t))
    0 ≤ D ∧ D ≤ P ∧ |deriv (fun s => hsEnergy 3 (fourier (θ s))) t| ≤ 3 * (P-D) := by
  have ht' := Ioo_subset_Icc_self ht
  have hf := Lifetime.slice h ht'
  rw [((h.hs_derivative 3 ht').hasDerivAt (Icc_mem_nhds ht.1 ht.2)).deriv,
    ← Wiener.tsum_eq ha hu hf]
  have hd := defect_bounds ha hu (Synthesis.moments hf)
  exact ⟨hd.1, hd.2, refined ha hu (Synthesis.moments hf) (Synthesis.fourier_symmetric _)⟩

/-- A stationary shear spends the full product on collinear pairs. -/
theorem shear (ha : 1 < α) (hu : α ≤ 2) :
    ∃ g : Field, Datum g ∧ (∀ T : ℝ, 0 < T → ∃ v : Velocity, Solves α g T (fun _ => g) v) ∧
      0 < defect α (fourier g) ∧
      defect α (fourier g) = (wiener α g).toReal * hsEnergy 3 (fourier g) := by
  let g := Constant.wave p
  have hg : Datum g := by
    refine ⟨⟨Constant.smooth_wave p, Constant.periodic_wave p⟩, ?_⟩
    apply Complex.ofReal_injective
    rw [← FourierUnique.fourier_zero, Constant.fourier_wave]
    simp [p_ne.symm, (neg_ne_zero.mpr p_ne).symm]
  have hm := Synthesis.moments hg.regular
  have hg₀ : fourier g p ≠ 0 := by
    have hn : p ≠ -p := fun e => p_ne (neg_eq_self.mp e.symm)
    norm_num [g, Constant.fourier_wave, hn]
  refine ⟨g,hg,fun T hT => ⟨_, Constant.solves_wave α T p hT⟩, defect_pos_of_mode ha hu hm p_ne hg₀,?_⟩
  rw [← Wiener.tsum_eq ha hu hg.regular]
  apply (defect_sum ha hu hm).unique
  refine (mass_sum ha hu hm).congr_fun ?_
  rintro ⟨x,y⟩
  dsimp only
  by_cases hx : x = p ∨ x = -p
  · by_cases hy : y = p ∨ y = -p
    · simp only [collinear, RateExample.wedge_zero hx hy, ite_true]
    · push Not at hy
      simp [collinear, mass, g, Constant.fourier_wave, hy.1, hy.2]
  · push Not at hx
    simp [collinear, mass, g, Constant.fourier_wave, hx.1, hx.2]

/-- The exact two-parameter region. The high-frequency examples force
C ≥ 3 even if the collinear correction is allowed either sign. A single
stationary wave forces B ≤ C. -/
theorem optimal (ha : 1 < α) (hu : α < 2) (B C : ℝ) :
    (∀ f S θ u, Datum f → Solves α f S θ u → ∀ t ∈ Ioo 0 S,
      |deriv (fun s => hsEnergy 3 (fourier (θ s))) t| + B * defect α (fourier (θ t)) ≤
        C * ((wiener α (θ t)).toReal * hsEnergy 3 (fourier (θ t)))) ↔ 3 ≤ C ∧ B ≤ C := by
  constructor
  · intro h
    constructor
    · rcases le_total 0 B with hb | hb
      · apply necessary ha hu
        intro f S θ u hf hs t ht
        have hd := (interior_bounds ha hu.le hs ht).1
        rw [mul_assoc]
        exact (le_abs_self _).trans ((le_add_of_nonneg_right (mul_nonneg hb hd)).trans
          (h f S θ u hf hs t ht))
      · have hp : 0 < 3 - B := by linarith
        have hc : 3 ≤ 3 * (C-B) / (3-B) := by
          apply necessary ha hu
          intro f S θ u hf hs t ht
          have hr := (interior_bounds ha hu.le hs ht).2.2
          have hh := h f S θ u hf hs t ht
          have hn := mul_le_mul_of_nonneg_left hr (neg_nonneg.mpr hb)
          have hd := mul_le_mul_of_nonneg_left
            (le_abs_self (deriv (fun s => hsEnergy 3 (fourier (θ s))) t)) hp.le
          rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hp]
          linarith only [hh, hn, hd]
        linarith only [(le_div_iff₀ hp).mp hc]
    · obtain ⟨g,hg,hsol,hpos,heq⟩ := shear ha hu.le
      obtain ⟨v,hv⟩ := hsol 2 (by norm_num)
      have hh := h g 2 (fun _ => g) v hg hv 1 (by constructor <;> norm_num)
      rw [← heq] at hh
      exact le_of_mul_le_mul_right ((le_add_of_nonneg_left (abs_nonneg _)).trans hh) hpos
  · rintro ⟨hc,hb⟩ f S θ u _ hs t ht
    obtain ⟨h₀,h₁,h₂⟩ := interior_bounds ha hu.le hs ht
    linarith only [h₂, mul_le_mul_of_nonneg_right hb h₀,
      mul_le_mul_of_nonneg_right hc (sub_nonneg.mpr h₁)]

end GsqgSingular.SharpTrain

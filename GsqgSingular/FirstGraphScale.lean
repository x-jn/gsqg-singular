/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.PropagatorJetScale
public import GsqgSingular.Horizontal.Path
public import GsqgSingular.PropagatorMass

@[expose] public section

/-!
# The two clocks and the physical weights on the first strip

The selected linear solution lives on [−T,0]. The horizontal Fourier
space lives on [0,T]. Translation here is a homeomorphism, so that no
endpoint or part of a time supremum is lost.
-/

noncomputable section
set_option autoImplicit false
open Set
namespace GsqgSingular.FirstGraph
open Horizontal Propagator

/-- Retain separate parameters in numerical inequalities, before
substituting the powers of L. -/
structure Scale where
  L : ℝ
  T : ℝ
  l : ℝ
  r : ℝ
  η : ℝ
  large : 2 ≤ L
  duration : 0 < T
  freq : 0 < l
  amplitude : 0 < r
  ratio : 0 < η
  upper : η ≤ 1

namespace Scale

def first (α : ℝ) {L l : ℝ} (hL : 2 ≤ L) (hl : 0 < l) : Scale :=
  have h : 1 ≤ L := by linarith
  have h₀ := zero_lt_one.trans_le h
  ⟨L,L^40,l,1/L^78,jetRatio α L,hL,by positivity,hl,by positivity,
    (jetRatio_bounds h α).1,(jetRatio_bounds h α).2⟩

variable (p : Scale)

theorem one_le : 1 ≤ p.L := by linarith only [p.large]

theorem pos : 0 < p.L := zero_lt_one.trans_le p.one_le

abbrev I := Icc (-p.T) 0
abbrev J := Icc 0 p.T

def shift (s : p.I) : p.J :=
  ⟨s.val+p.T,by constructor <;> linarith only [s.property.1,s.property.2]⟩

def unshift (t : p.J) : p.I :=
  ⟨t.val-p.T,by constructor <;> linarith only [t.property.1,t.property.2]⟩

def clock : p.I ≃ₜ p.J where
  toFun := p.shift
  invFun := p.unshift
  left_inv s := Subtype.ext (add_sub_cancel_right s.val p.T)
  right_inv t := Subtype.ext (sub_add_cancel t.val p.T)
  continuous_toFun := by unfold shift; fun_prop
  continuous_invFun := by unfold unshift; fun_prop

section

variable {X : Type*} [TopologicalSpace X]

def rebase (f : C(p.J,X)) : C(p.I,X) := f.comp p.clock.toContinuousMap

def restore (f : C(p.I,X)) : C(p.J,X) := f.comp p.clock.symm.toContinuousMap

@[simp] theorem rebase_apply (f : C(p.J,X)) (s : p.I) :
    p.rebase f s = f (p.clock s) := rfl

@[simp] theorem restore_apply (f : C(p.I,X)) (t : p.J) :
    p.restore f t = f (p.clock.symm t) := rfl

@[simp] theorem rebase_restore (f : C(p.I,X)) : p.rebase (p.restore f) = f := by
  ext s
  simp

@[simp] theorem restore_rebase (f : C(p.J,X)) : p.restore (p.rebase f) = f := by
  ext t
  simp

end

section

variable {X : Type*} [NormedAddCommGroup X]

@[simp] theorem rebase_zero : p.rebase (0 : C(p.J,X)) = 0 := rfl

theorem rebase_add (f g : C(p.J,X)) : p.rebase (f+g) = p.rebase f + p.rebase g := rfl

theorem rebase_neg (f : C(p.J,X)) : p.rebase (-f) = - p.rebase f := rfl

theorem rebase_sub (f g : C(p.J,X)) : p.rebase (f-g) = p.rebase f - p.rebase g := rfl

end

def ρ : ℝ → ℝ := firstRadius p.l 1 p.T

def v : ℝ → ℝ := fun _ => p.r

def w : ℕ → ℝ → ℝ := firstJetWeight p.η p.r

def width (j : ℕ) : ℝ := p.w j 0

theorem width_pos (j : ℕ) : 0 < p.width j :=
  firstJetWeight_pos p.ratio p.amplitude j 0

theorem le_width (j : ℕ) : p.r ≤ p.width j :=
  (firstJetWeight_ratios p.ratio p.upper p.amplitude.le j 0).1.trans
    (mul_le_of_le_one_left (p.width_pos j).le p.upper)

theorem width_mono : Monotone p.width := by
  intro i j h
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀
    ((one_le_inv₀ p.ratio).mpr p.upper) (Nat.add_le_add_right h 1)) p.amplitude.le

theorem radius (s : p.I) : p.l/32 ≤ p.ρ s ∧ p.ρ s ≤ p.l/16 := by
  have h := firstRadius_bounds p.freq zero_lt_one p.duration s.property
  unfold ρ
  unfold baseRadius at h
  constructor <;> linarith only [h.1,h.2]

theorem continuous_radius : Continuous p.ρ := firstRadius_continuous _ _ _

def W : Weights p.J where
  ω := ContinuousMap.const _ p.l
  ρ := ⟨fun t => p.ρ (p.clock.symm t),p.continuous_radius.comp
    (continuous_subtypeVal.comp p.clock.symm.continuous)⟩
  w := ContinuousMap.const _ 1
  ω_pos _ := p.freq
  ρ_nonneg t := (div_nonneg p.freq.le (by norm_num)).trans (p.radius (p.clock.symm t)).1
  w_pos _ := zero_lt_one

@[simp] theorem omega_eq (t : p.J) : p.W.ω t = p.l := rfl

@[simp] theorem time_eq (t : p.J) : p.W.w t = 1 := rfl

theorem rho_eq (t : p.J) : p.W.ρ t = p.ρ (p.clock.symm t) := rfl

theorem rho_le (t : p.J) : p.W.ρ t ≤ p.l/16 := (p.radius (p.clock.symm t)).2

theorem factor_eq (k : ℝ) (s : p.I) :
    p.W.factor k (p.clock s) = Real.exp (p.ρ s * |k|) := by
  rw [Weights.factor,p.time_eq,p.rho_eq,Homeomorph.symm_apply_apply,div_one]

/-- Both comparisons hold for all real frequencies, uniformly when the
physical frequency multiplier ranges over a compact positive interval. -/
theorem P_upper (k : ℝ) {M j : ℕ} (hj : j ≤ M) :
    P p.l k ^ j ≤ (1+p.l)^M * (1+|k|)^j := by
  have hl := p.freq
  have he : P p.l k ≤ (1+p.l) * (1+|k|) := by
    unfold P
    linarith only [hl,abs_nonneg k]
  refine (pow_le_pow_left₀ (P_nonneg hl.le k) he j).trans ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (le_add_of_nonneg_right hl.le) hj) (by positivity)

theorem P_lower (k : ℝ) {M j : ℕ} (hj : j ≤ M) :
    (1+|k|)^j ≤ (1+p.l⁻¹)^M * P p.l k ^ j := by
  have hl := p.freq
  have he : 1+|k| ≤ (1+p.l⁻¹) * P p.l k := by
    rw [P,add_mul,one_mul,mul_add p.l⁻¹,← mul_assoc p.l⁻¹,inv_mul_cancel₀ hl.ne']
    linarith only [inv_pos.mpr hl,mul_nonneg hl.le (abs_nonneg k)]
  refine (pow_le_pow_left₀ (by positivity) he j).trans ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (le_add_of_nonneg_right (inv_pos.mpr hl).le) hj)
    (pow_nonneg (P_nonneg hl.le _) _)

end Scale
end GsqgSingular.FirstGraph

/-!
# One weighted supremum and its two uses

Each supremum is over a nonempty compact time interval and the
involved seminorm is continuous. The elementary bounds do not rely
on conventions for an empty set or for an unbounded range.
-/

namespace GsqgSingular.FirstGraph.Scale
open Horizontal Horizontal.VerticalJet Propagator

variable (p : Scale)

section

variable {X : Type*} [NormedAddCommGroup X] {k d w B : ℝ} {q : X → ℝ}
    {f : C(p.I,X)}

def part (k d w : ℝ) (q : X → ℝ) (f : C(p.I,X)) :=
  sSup (range (fun s : p.I => Real.exp (p.ρ s * |k|) * d * q (f s) / w))

theorem part_le (h : ∀ s : p.I, Real.exp (p.ρ s * |k|) * d * q (f s) / w ≤ B) :
    p.part k d w q f ≤ B := by
  have : Nonempty p.I := ⟨⟨0,right_mem_Icc.mpr (neg_nonpos.mpr p.duration.le)⟩⟩
  exact csSup_le (range_nonempty _) (by rintro _ ⟨s,rfl⟩; exact h s)

theorem le_part (k d w : ℝ) (hq : Continuous q) (f : C(p.I,X)) (s : p.I) :
    Real.exp (p.ρ s * |k|) * d * q (f s) / w ≤ p.part k d w q f := by
  have h : Continuous (fun s : p.I => Real.exp (p.ρ s * |k|) * d * q (f s) / w) :=
    ((((p.continuous_radius.comp continuous_subtypeVal).mul continuous_const).rexp.mul
      continuous_const).mul (hq.comp f.continuous)).div_const _
  exact le_csSup (isCompact_range h).bddAbove (mem_range_self s)

theorem part_nonneg (k : ℝ) (hd : 0 ≤ d) (hw : 0 ≤ w)
    (hq : Continuous q) (h : ∀ x, 0 ≤ q x) (f : C(p.I,X)) :
    0 ≤ p.part k d w q f :=
  let s : p.I := ⟨0,right_mem_Icc.mpr (neg_nonpos.mpr p.duration.le)⟩
  (div_nonneg (mul_nonneg (mul_nonneg (Real.exp_pos _).le hd) (h (f s))) hw).trans
    (p.le_part k d w hq f s)

theorem part_add (k : ℝ) (hd : 0 ≤ d) (hw : 0 ≤ w)
    (hq : Continuous q) (h : ∀ x y, q (x+y) ≤ q x + q y) (f g : C(p.I,X)) :
    p.part k d w q (f+g) ≤ p.part k d w q f + p.part k d w q g := by
  apply p.part_le
  intro s
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (h (f s) (g s))
    (mul_nonneg (Real.exp_pos _).le hd)) hw).trans ?_
  rw [mul_add,add_div]
  exact add_le_add (p.le_part k d w hq f s) (p.le_part k d w hq g s)

theorem part_neg (k d w : ℝ) (h : ∀ x, q (-x) = q x) (f : C(p.I,X)) :
    p.part k d w q (-f) = p.part k d w q f := by
  simp only [part,neg_apply,h]

end

variable {E : Set ℝ} [CompactSpace E] {M : ℕ}
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (ι : Jet E M →L[ℝ] H)

def energy (k : ℝ) (f : C(p.I, Jet E M)) :=
  graphEnergy ι p.ρ p.v k f

def jet (k : ℝ) (f : C(p.I, Jet E M)) :=
  graphJets p.ρ p.w k f

def total (k : ℝ) (f : C(p.I, Jet E M)) :=
  graphIntegrand ι p.L p.ρ p.v p.w k f

theorem total_eq (k : ℝ) (f : C(p.I, Jet E M)) :
    p.total ι k f = energyDiscount p.L k * p.energy ι k f +
      ∑ j ∈ Finset.range (M+1), p.jet k f j := rfl

theorem energy_eq (k : ℝ) (f : C(p.I, Jet E M)) :
    p.energy ι k f = p.part k ((1+|k|)^M * Real.sqrt 2) p.r (fun x => ‖ι x‖) f := by
  change p.part k (vFactor M |k|) p.r (fun x => ‖ι x‖) f = _
  rw [vFactor,abs_abs]

theorem jet_eq (k : ℝ) (f : C(p.I, Jet E M)) (j : ℕ) :
    p.jet k f j = p.part k ((1+|k|)^(M-j)) (p.width j)
      (fun x => ‖component E M j x‖) f := by
  change p.part k (horizontal M |k| j) (p.width j) (fun x => ‖component E M j x‖) f = _
  rw [horizontal,abs_abs]

theorem discount_nonneg (k : ℝ) : 0 ≤ energyDiscount p.L k := by
  have hl := p.pos
  exact (le_of_lt (by positivity : 0 < 1/p.L^5)).trans (discount_bounds p.one_le k).1

theorem energy_nonneg (k : ℝ) (f : C(p.I, Jet E M)) : 0 ≤ p.energy ι k f := by
  rw [p.energy_eq]
  exact p.part_nonneg k (by positivity) p.amplitude.le ι.continuous.norm
    (fun _ => norm_nonneg _) f

theorem jet_nonneg (k : ℝ) (f : C(p.I, Jet E M)) (j : ℕ) : 0 ≤ p.jet k f j := by
  rw [p.jet_eq]
  exact p.part_nonneg k (by positivity) (p.width_pos j).le (component E M j).continuous.norm
    (fun _ => norm_nonneg _) f

theorem discounted_le (k : ℝ) (f : C(p.I, Jet E M)) :
    energyDiscount p.L k * p.energy ι k f ≤ p.total ι k f :=
  le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => p.jet_nonneg _ _ _)

theorem jets_le (k : ℝ) (f : C(p.I, Jet E M)) :
    (∑ j ∈ Finset.range (M+1), p.jet k f j) ≤ p.total ι k f :=
  le_add_of_nonneg_left (mul_nonneg (p.discount_nonneg _) (p.energy_nonneg _ _ _))

theorem jet_le_total (k : ℝ) (f : C(p.I, Jet E M)) {j : ℕ} (hj : j ≤ M) :
    p.jet k f j ≤ p.total ι k f :=
  (Finset.single_le_sum (f := p.jet k f) (fun _ _ => p.jet_nonneg _ _ _)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))).trans (p.jets_le _ _ _)

theorem total_nonneg (k : ℝ) (f : C(p.I, Jet E M)) : 0 ≤ p.total ι k f :=
  (mul_nonneg (p.discount_nonneg _) (p.energy_nonneg _ _ _)).trans (p.discounted_le _ _ _)

theorem energy_le_total (k : ℝ) (f : C(p.I, Jet E M)) :
    p.energy ι k f ≤ p.L^5 * p.total ι k f := by
  have hl := p.pos
  rw [← div_le_iff₀' (by positivity : 0 < p.L^5),← inv_mul_eq_div,← one_div]
  exact (mul_le_mul_of_nonneg_right (discount_bounds p.one_le k).1
    (p.energy_nonneg _ _ _)).trans (p.discounted_le _ _ _)

theorem energy_add (k : ℝ) (f g : C(p.I,Jet E M)) :
    p.energy ι k (f+g) ≤ p.energy ι k f + p.energy ι k g := by
  rw [p.energy_eq,p.energy_eq,p.energy_eq]
  exact p.part_add k (by positivity) p.amplitude.le ι.continuous.norm
    (fun x y => by rw [map_add]; exact norm_add_le _ _) f g

theorem jet_add (k : ℝ) (f g : C(p.I,Jet E M)) (j : ℕ) :
    p.jet k (f+g) j ≤ p.jet k f j + p.jet k g j := by
  rw [p.jet_eq,p.jet_eq,p.jet_eq]
  exact p.part_add k (by positivity) (p.width_pos j).le (component E M j).continuous.norm
    (fun x y => by rw [map_add]; exact norm_add_le _ _) f g

theorem total_add (k : ℝ) (f g : C(p.I,Jet E M)) :
    p.total ι k (f+g) ≤ p.total ι k f + p.total ι k g := by
  rw [p.total_eq,p.total_eq,p.total_eq,add_add_add_comm (_ * _) _ (_ * _),
    ← mul_add,← Finset.sum_add_distrib]
  exact add_le_add (mul_le_mul_of_nonneg_left (p.energy_add _ _ _ _) (p.discount_nonneg _))
    (Finset.sum_le_sum fun _ _ => p.jet_add _ _ _ _)

@[simp] theorem energy_neg (k : ℝ) (f : C(p.I,Jet E M)) :
    p.energy ι k (-f) = p.energy ι k f := by
  rw [p.energy_eq,p.energy_eq]
  exact p.part_neg _ _ _ (fun x => by rw [map_neg,norm_neg]) _

@[simp] theorem jet_neg (k : ℝ) (f : C(p.I,Jet E M)) (j : ℕ) :
    p.jet k (-f) j = p.jet k f j := by
  rw [p.jet_eq,p.jet_eq]
  exact p.part_neg _ _ _ (fun x => by rw [map_neg,norm_neg]) _

@[simp] theorem total_neg (k : ℝ) (f : C(p.I,Jet E M)) :
    p.total ι k (-f) = p.total ι k f := by
  simp only [p.total_eq,p.energy_neg,p.jet_neg]

end GsqgSingular.FirstGraph.Scale

/-!
# Comparison at one frequency

The energy is estimated from the zeroth vertical component only.
Using the whole norm of the jet at this step would lose M horizontal
derivatives. The reverse estimate needs no lower bound on the embedding.
-/

namespace GsqgSingular.FirstGraph
open Horizontal Horizontal.VerticalJet Propagator

variable {E : Set ℝ} [CompactSpace E] {M : ℕ}
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

def Dominated (ι : Jet E M →L[ℝ] H) (C : ℝ) : Prop :=
  ∀ x, Real.sqrt 2 * ‖ι x‖ ≤ C * ‖component E M 0 x‖

namespace Scale

variable (p : Scale) (ι : Jet E M →L[ℝ] H) {C : ℝ}

/-- Constants for ordinary jet cost, full cost and reverse comparison. -/
def unitCost (M : ℕ) := (1+p.l⁻¹)^M / p.r

def upperCost (M : ℕ) (C : ℝ) := (C + ((M:ℝ)+1)) * p.unitCost M

def lowerCost (M : ℕ) := (1+p.l)^M * p.width M

theorem unitCost_pos (M : ℕ) : 0 < p.unitCost M := by
  have hl := p.freq
  have hr := p.amplitude
  unfold unitCost
  positivity

theorem upperCost_nonneg (M : ℕ) (hc : 0 ≤ C) : 0 ≤ p.upperCost M C :=
  mul_nonneg (by positivity) (p.unitCost_pos M).le

theorem lowerCost_pos (M : ℕ) : 0 < p.lowerCost M := by
  have hl := p.freq
  exact mul_pos (by positivity) (p.width_pos M)

theorem component_bound (k : ℝ) (f : C(p.J,Jet E M)) (s : p.I)
    {j : ℕ} (hj : j ≤ M) :
    Real.exp (p.ρ s * |k|) * (1+|k|)^(M-j) * ‖component E M j (p.rebase f s)‖ ≤
      (1+p.l⁻¹)^M * p.W.envelope k f := by
  have he := p.W.le_envelope k f (p.clock s)
  rw [p.factor_eq,p.omega_eq] at he
  have hd := component_le_A p.freq.le k (p.rebase f s) (by omega : j+(M-j) ≤ M)
  have hl := p.freq
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (p.P_lower k (Nat.sub_le M j)) (Real.exp_pos _).le) (norm_nonneg _)).trans ?_
  rw [mul_left_comm (Real.exp _),mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left hd (Real.exp_pos _).le).trans he

theorem jet_bound (k : ℝ) (f : C(p.J,Jet E M)) {j : ℕ} (hj : j ≤ M) :
    p.jet k (p.rebase f) j ≤ p.unitCost M * p.W.envelope k f := by
  rw [p.jet_eq,unitCost,div_mul_eq_mul_div]
  apply p.part_le
  intro s
  refine (div_le_div_of_nonneg_right (p.component_bound k f s hj) (p.width_pos _).le).trans ?_
  exact div_le_div_of_nonneg_left
    (mul_nonneg (pow_nonneg (add_nonneg zero_le_one (inv_pos.mpr p.freq).le) _)
      (p.W.envelope_nonneg _ _)) p.amplitude (p.le_width j)

theorem energy_bound (hc : 0 ≤ C) (hι : Dominated ι C)
    (k : ℝ) (f : C(p.J,Jet E M)) :
    p.energy ι k (p.rebase f) ≤ C * (p.unitCost M * p.W.envelope k f) := by
  rw [p.energy_eq,unitCost,div_mul_eq_mul_div,← mul_div_assoc]
  apply p.part_le
  intro s
  apply div_le_div_of_nonneg_right _ p.amplitude.le
  have hd := p.component_bound k f s (Nat.zero_le M)
  rw [Nat.sub_zero] at hd
  rw [← mul_assoc (Real.exp _) _ (Real.sqrt 2),mul_assoc (_ * _)]
  refine (mul_le_mul_of_nonneg_left (hι _) (by positivity)).trans ?_
  rw [mul_left_comm (_ * _) C]
  exact mul_le_mul_of_nonneg_left hd hc

theorem all_bound (hc : 0 ≤ C) (hι : Dominated ι C)
    (k : ℝ) (f : C(p.J,Jet E M)) :
    p.energy ι k (p.rebase f) +
      (∑ j ∈ Finset.range (M+1), p.jet k (p.rebase f) j) ≤
      p.upperCost M C * p.W.envelope k f := by
  refine (add_le_add (p.energy_bound ι hc hι k f) (Finset.sum_le_sum fun j hj =>
    p.jet_bound k f (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))).trans ?_
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_succ,
    upperCost,mul_assoc,add_mul C]

theorem total_bound (hc : 0 ≤ C) (hι : Dominated ι C)
    (k : ℝ) (f : C(p.J,Jet E M)) :
    p.total ι k (p.rebase f) ≤ p.upperCost M C * p.W.envelope k f := by
  rw [p.total_eq]
  exact (add_le_add (mul_le_of_le_one_left (p.energy_nonneg _ _ _)
    (discount_bounds p.one_le k).2) le_rfl).trans (p.all_bound ι hc hι k f)

/-- Recover a vertical derivative at the full remaining horizontal order. -/
theorem jet_lower (k : ℝ) (f : C(p.I,Jet E M)) (s : p.I) (j : ℕ) :
    Real.exp (p.ρ s * |k|) * (1+|k|)^(M-j) * ‖component E M j (f s)‖ ≤
      p.width j * p.jet k f j := by
  rw [p.jet_eq,← div_le_iff₀' (p.width_pos _)]
  exact p.le_part _ _ _ (component E M j).continuous.norm f s

theorem energy_lower (k : ℝ) (f : C(p.I,Jet E M)) (s : p.I) :
    Real.exp (p.ρ s * |k|) * ((1+|k|)^M * Real.sqrt 2) * ‖ι (f s)‖ ≤
      p.r * p.energy ι k f := by
  rw [p.energy_eq,← div_le_iff₀' p.amplitude]
  exact p.le_part _ _ _ ι.continuous.norm f s

theorem component_lower (k : ℝ) (f : C(p.I,Jet E M)) (s : p.I)
    {j : ℕ} (hj : j ≤ M) :
    Real.exp (p.ρ s * |k|) * (P p.l k ^ (M-j) * ‖component E M j (f s)‖) ≤
      p.lowerCost M * p.jet k f j := by
  have hl := p.freq
  rw [← mul_assoc]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (p.P_upper k (Nat.sub_le M j)) (Real.exp_pos _).le) (norm_nonneg _)).trans ?_
  rw [mul_left_comm (Real.exp _),mul_assoc,lowerCost,mul_assoc (_ ^ _) (p.width M)]
  exact mul_le_mul_of_nonneg_left ((p.jet_lower k f s j).trans
    (mul_le_mul_of_nonneg_right (p.width_mono hj) (p.jet_nonneg _ _ _))) (by positivity)

theorem envelope_jets (k : ℝ) (f : C(p.J,Jet E M)) :
    p.W.envelope k f ≤ p.lowerCost M *
      ∑ j ∈ Finset.range (M+1), p.jet k (p.rebase f) j := by
  refine p.W.envelope_le _ _ (mul_nonneg (p.lowerCost_pos _).le
    (Finset.sum_nonneg fun _ _ => p.jet_nonneg _ _ _)) ?_
  intro t
  obtain ⟨s,rfl⟩ := p.clock.surjective t
  rw [p.factor_eq,p.omega_eq,A,Finset.mul_sum,← Fin.sum_univ_eq_sum_range,Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have h := p.component_lower k (p.rebase f) s (Nat.lt_succ_iff.mp i.isLt)
  rw [component_val] at h
  exact h

theorem envelope_total (k : ℝ) (f : C(p.J,Jet E M)) :
    p.W.envelope k f ≤ p.lowerCost M * p.total ι k (p.rebase f) :=
  (p.envelope_jets k f).trans (mul_le_mul_of_nonneg_left (p.jets_le _ _ _)
    (p.lowerCost_pos _).le)

end Scale
end GsqgSingular.FirstGraph

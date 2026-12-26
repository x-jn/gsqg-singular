/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.PacketBudgetForm
public import GsqgSingular.PacketBudgetMarked
public import GsqgSingular.GraphKernelAllOrders

@[expose] public section

/-!
# A common first-order radius for the concrete graph kernel

The low-order budget precedes the choice of the differentiated order.
A larger constant depending on that order is used at most m times,
independently of the arity of the convolution.
-/

noncomputable section
namespace GsqgSingular.PacketBudget
open Finset Filter Horizontal Horizontal.VerticalJet GraphKernel

variable {p n m i h : ℕ} {α ε ω Q t B L T r x y : ℝ} {φ : ℝ → ℝ} {Z : Carrier.Coeff}

abbrev pairJet (ε : ℝ) (m : ℕ) := ℕ × ℤ → Jet (domain ε) m

def entry (ω : ℝ) (u : pairJet ε m) (z : ℕ × ℤ) := A ω z.2 (u z)

def firstEntry (hm : 0 < m) (ω : ℝ) (u : pairJet ε m) (z : ℕ × ℤ) :=
  A ω z.2 (firstJet hm (u z))

def mixedEntry (hm : 0 < m) (t ω : ℝ) (u : pairJet ε m) (z : ℕ × ℤ) :=
  8 * tameCost hm t ω z.2 (u z)

theorem mixed_nonneg (hm : 0 < m) (ht : 1 ≤ t) (hω : 0 ≤ ω)
    (u : pairJet ε m) (z : ℕ × ℤ) : 0 ≤ mixedEntry hm t ω u z :=
  mul_nonneg (by norm_num) (tameCost_nonneg hm ht hω _ _)

def firstRadius (p : ℕ) (B : ℝ) (A : ℕ × ℤ → ℝ) := 8 * (inputRadius p B A + 1)

theorem firstRadius_nonneg {A : ℕ × ℤ → ℝ} (hB : 0 ≤ B)
    (hA : ∀ z ∈ Carrier.pairs p, 0 ≤ A z) : 0 ≤ firstRadius p B A := by
  have : 0 ≤ inputRadius p B A := sum_nonneg fun z hz =>
    mul_nonneg (pow_nonneg hB _) (hA z hz)
  unfold firstRadius
  positivity

theorem mixed_input {X Y : ℕ × ℤ → ℝ} {μ : ℝ} (hm : 0 < m)
    (hμ : 0 < μ) (hB : 0 ≤ B) (ht : 1 ≤ t) (hT : inputRadius p B Y ≤ t)
    {u : pairJet ε m} (hx : ∀ z ∈ Carrier.pairs p, firstEntry hm ω u z ≤ inputEnvelope X μ z)
    (hy : ∀ z ∈ Carrier.pairs p, entry ω u z ≤ inputEnvelope Y μ z) :
    ∑ z ∈ Carrier.pairs p, (B*μ)^z.1 * mixedEntry hm t ω u z ≤ firstRadius p B X * μ := by
  have ht' : 0 < t := zero_lt_one.trans_le ht
  have h₀ := pair_input (A := X) hμ hB hx
  have h₁ := pair_input (A := Y) hμ hB hy
  have h₂ : (∑ z ∈ Carrier.pairs p, (B*μ)^z.1 * entry ω u z) / t ≤ μ :=
    (div_le_iff₀ ht').mpr (h₁.trans ((mul_le_mul_of_nonneg_right hT hμ.le).trans_eq (mul_comm t μ)))
  calc
    _ = 8 * ((∑ z ∈ Carrier.pairs p, (B*μ)^z.1 * firstEntry hm ω u z) +
        (∑ z ∈ Carrier.pairs p, (B*μ)^z.1 * entry ω u z) / t) := by
      rw [Finset.sum_div,← sum_add_distrib,mul_sum]
      refine sum_congr rfl fun z _ => ?_
      unfold mixedEntry tameCost firstEntry entry
      ring
    _ ≤ 8 * (inputRadius p B X * μ + μ) := by
      exact mul_le_mul_of_nonneg_left (add_le_add h₀ h₂) (by norm_num)
    _ = _ := by unfold firstRadius; ring

theorem kernel_entry (D : KernelData ε m) (hω : 0 ≤ ω) (ht : 1 ≤ t)
    (u : pairJet ε m) (v : Carrier.Word n) [Nonempty (Fin n)] :
    A ω (∑ j, Carrier.pitches v j) (D.result hω (Carrier.pitches v) fun j => u (v j)) ≤
      tameConstant D t * ((n:ℝ)+1)^m * ∏ j, mixedEntry D.order t ω u (v j) := by
  refine ((D.tuple hω (Carrier.pitches v) (fun j => u (v j))).tame ht).trans_eq ?_
  simp only [KernelData.tuple,Tuple.budget,tameConstant,mixedEntry,Carrier.pitches,
    prod_mul_distrib,prod_const,card_univ,Fintype.card_fin]
  ring

/-- Extend to the empty word for the type of the majorant. The potential
and all its estimates use only words of arity at least two. -/
def kernel (D : KernelData ε m) (hω : 0 ≤ ω) (u : pairJet ε m) (v : Carrier.Word n) :
    Jet (domain ε) m :=
  if hn : 0 < n then
    letI : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
    D.result hω (Carrier.pitches v) (fun j => u (v j))
  else 0

theorem kernel_budget (D : KernelData ε m) (hω : 0 ≤ ω) (ht : 1 ≤ t)
    (u : pairJet ε m) (v : Carrier.Word n) (hn : 0 < n) :
    A ω (Carrier.freq v) (kernel D hω u v) ≤
      tameConstant D t * ((n:ℝ)+1)^m * ∏ j, mixedEntry D.order t ω u (v j) := by
  let _ : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  have he : (Carrier.freq v : ℝ) = ∑ j, Carrier.pitches v j := by
    simp only [Carrier.freq,Carrier.pitches,Int.cast_sum]
  rw [he,kernel,dite_eq_left hn]
  exact kernel_entry D hω ht u v

theorem kernel_value (H : Carrier.Region α ε ω φ) (hm : 0 < m)
    (hq : ProfileJet ε m (fun s => (GraphLevel.signedDensity φ s : ℂ)) Q)
    {u : pairJet ε m} (hu : ∀ z ∈ Carrier.pairs p, value 0 (u z) = Z z.1 z.2)
    {v : Carrier.Word n} (hv : v ∈ Carrier.tuples p n) (hn : 0 < n) :
    value 0 (kernel (H.data hm hq) H.scale u v) = Carrier.term α ε ω φ Z v := by
  rw [kernel,dite_eq_left hn]
  exact H.term_value hn hm hq (fun j => u (v j))
    (fun j => hu _ (Carrier.mem_tuples.mp hv j))

theorem kernel_term (H : Carrier.Region α ε ω φ) (hm : 0 < m)
    (hq : ProfileJet ε m (fun s => (GraphLevel.signedDensity φ s : ℂ)) Q) (ht : 1 ≤ t)
    {u : pairJet ε m} (hu : ∀ z ∈ Carrier.pairs p, value 0 (u z) = Z z.1 z.2)
    {v : Carrier.Word n} (hv : v ∈ Carrier.tuples p n) (hn : 0 < n) (y : ℝ) :
    ‖Carrier.term α ε ω φ Z v y‖ ≤
      tameConstant (H.data hm hq) t * ((n:ℝ)+1)^m * ∏ j, mixedEntry hm t ω u (v j) := by
  rw [← kernel_value H hm hq hu hv hn]
  refine (value_le 0 _ y).trans ((norm_component_le _ _ 0 _).trans ?_)
  exact (norm_le_A H.scale (Carrier.freq v) _).trans
    (kernel_budget (H.data hm hq) H.scale ht u v hn)

/-- No multilinear kernel estimate is assumed in this result. Its only
coefficient hypotheses concern the finitely many input jets. -/
theorem kernel_remainder {X Y : ℕ × ℤ → ℝ} (hp : 1 ≤ p) (hB : 1 ≤ B)
    (hX : ∀ z ∈ Carrier.pairs p, 0 ≤ X z) (hL : 1 ≤ L)
    (hs : firstRadius p B X * L^(-40:ℝ) ≤ 1/2)
    (H : Carrier.Region α ε ω φ) (hm : 0 < m)
    (hq : ProfileJet ε m (fun s => (GraphLevel.signedDensity φ s : ℂ)) Q)
    (ht : 1 ≤ t) (hT : inputRadius p B Y ≤ t)
    {u : pairJet ε m} (hu : ∀ z ∈ Carrier.pairs p, value 0 (u z) = Z z.1 z.2)
    (hx : ∀ z ∈ Carrier.pairs p, firstEntry hm ω u z ≤ inputEnvelope X (L^(-40:ℝ)) z)
    (hy : ∀ z ∈ Carrier.pairs p, entry ω u z ≤ inputEnvelope Y (L^(-40:ℝ)) z)
    (hr : |r| ≤ L^(-78:ℝ)) (x y : ℝ) :
    let U := phasedTerm α ε ω φ Z x y
    let f := fun j : ℕ => (r:ℂ)^j * ∑ k ∈ Carrier.shell j,
      GraphKernel.phase (k*x) * Carrier.form α ε ω φ p Z j k y
    Summable (evaluate p U r) ∧ Summable f ∧
    (∑' n, evaluate p U r n) = ∑' j, f j ∧
    ‖(∑' n, evaluate p U r n) - ∑ j ∈ Icc 1 p, f j‖ ≤
      majorant p m (tameConstant (H.data hm hq) t) (firstRadius p B X) * r^2 * L^defect p := by
  have hμ := Real.rpow_pos_of_pos (zero_lt_one.trans_le hL) (-40:ℝ)
  have hB' := zero_le_one.trans hB
  exact form_remainder hL hp hB (tameConstant_nonneg _ ht) (firstRadius_nonneg hB' hX) hs
    (fun z _ => mixed_nonneg hm ht H.scale u z)
    (fun n hn v hv => kernel_term H hm hq ht hu hv (by omega) y)
    (mixed_input hm hμ hB' ht hT hx hy) hr

end GsqgSingular.PacketBudget

/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.StripLimitOrderedUpdate
public import GsqgSingular.TrialUpdate

@[expose] public section

/-!
# From the one-step choices to the singularity with both exact orders

The geometric check is made on true physical prefixes. The only
derivative estimate for each layer is the fourth-order cap. The
time windows follow from the frame equations of the selected stages.
-/

noncomputable section
open Set MeasureTheory Filter
namespace GsqgSingular.StripLimit
open SmoothStability Scales LayerScale FrameChain TrialUpdate
open Schauder (Window)
open FiniteHistory (strip physical controlled datum caps)

variable {α b first c C D r R τ c₀ : ℝ} {W : ℕ → Window} {d : WaveBounds}
variable {n : ℕ} {B : ℝ}

/-- Normalized geometric conditions only, with Euclidean radii on the
lift. The pointwise range is provided separately by passive transport. -/
def Shape (f : Field) (δ r R : ℝ) : Prop :=
  (∀ x, PV.radius x < r * δ → f x = 1) ∧
  ∃ E : Set Point, MeasurableSet E ∧ r * δ ^ 2 ≤ volume.real E ∧
    ∀ x ∈ E, PV.radius x ≤ R * δ ∧ f x ≤ 1/2

theorem Shape.flatDrop {f : Field} {δ : ℝ} (h : Shape f δ r R)
    (hf : ∀ x, f x ∈ Icc 0 1) (hr : 0 < r) (hd : 0 < δ) : FlatDrop f δ r R := by
  have h₀ := h.1 0 (by simpa [PV.radius,PV.sqLen] using mul_pos hr hd)
  refine ⟨⟨fun x => (hf x).2.trans_eq h₀.symm, ?_⟩,
    fun x => (sub_le_self _ (hf x).1).trans_eq h₀, fun x hx => (h.1 x hx).trans h₀.symm⟩
  obtain ⟨E,hE,hvol,he⟩ := h.2
  refine ⟨E,hE,hvol,fun x hx => ⟨(he x hx).1,?_⟩⟩
  linarith only [h₀,(he x hx).2]

/-- The geometry is needed only on the complete slab after the
fourth-order estimate has prevented the clock from slowing down. -/
def prefixEstimates (hα : 1 < α) (hu : α < 2) (b first D r R : ℝ)
    {W : ℕ → Window} {lo hi : ℕ → ℝ} (n : ℕ) (B : ℝ)
    (z : Schauder.Trials W lo hi) (g : Lengths) : Prop :=
  let q := strip hα hu.le B (T_pos b) n z
  ∀ s ∈ Ioc 0 (T b), physical hα hu n B z s →
    (∀ t ∈ Icc 0 s, controlled b first D n g q t) ∧
    (s = T b → ∀ i ≤ n, ∀ t ∈ Icc 0 (T b), Shape (q i t) (width b first g i t) r R)

/-- A single continuously parametrized chain suffices. No extension
property for arbitrary incoming frame families is required here. -/
theorem ordered_update_of_chain (hα : 1 < α) (hu : α < 2) (hb : 0 < b)
    (hf : 0 < first) (hr : 0 < r) (hC : 1 ≤ C) (hroom : room α b c)
    (hl : laws d α b c C τ c₀)
    {s : Trials W α b first c C → Wave → Smooth → Prop}
    {u : ℕ → Trials W α b first c C → Stage b → Wave → Smooth → Prop}
    {p : ℕ → Entry (Trials W α b first c C) b}
    (hp' : phased W s u d α c C τ c₀ n p)
    (hp : ∀ x, agrees n p x → prefixEstimates hα hu b first D r R n B x (rowLengths p x)) :
    orderedUpdate hα hu b first c (budget d c₀ C) D r R c C τ W
      (lower α b first C) (upper α b first c) n B := by
  have ha := zero_lt_one.trans hα
  obtain ⟨F,hFc,hFa,hF⟩ := makeUpdate ha hb hC hroom hp'
  refine ⟨F,hFc,hFa,fun x hx => ?_⟩
  have hg : Growth b c (budget d c₀ C) n (rowLengths p x) := hp'.growth_at hl x
  have hq := hp x (hF x hx)
  have hfull (h : physical hα hu n B x (T b)) (i : ℕ) (hi : i ≤ n)
      (t : ℝ) (ht : t ∈ Icc 0 (T b)) :
      FlatDrop (strip hα hu.le B (T_pos b) n x i t)
        (width b first (rowLengths p x) i t) r R :=
    ((hq _ (right_mem_Ioc.mpr (T_pos _)) h).2 rfl i hi t ht).flatDrop
      (strip_range hα hu B (T_pos b) n x i ht) hr (hg.width hf hi ht)
  refine ⟨rowLengths p x,hg,fun i hi => (hF x hx i hi).2,?_,fun h => ⟨?_,hfull h⟩⟩
  · dsimp only [FiniteHistory.recovery]
    refine fun t ht h => ⟨(hq t ht h).1,fun he => ?_⟩
    subst t
    exact (hfull h n le_rfl _ (right_mem_Icc.mpr (T_pos _).le)).1
  · exact endStretch_of_stages (y := fun i => (p i).y x) (fun i hi => (hp'.2.1 i hi).2 x)


theorem ordered_update_of_steps (hα : 1 < α) (hu : α < 2) (hb : 0 < b)
    (hf : 0 < first) (hr : 0 < r) (hC : 1 ≤ C) (hroom : room α b c) (hd : d.good)
    (ht : 0 ≤ τ) (ht' : τ ≤ 1) (h₀ : 0 < c₀) (hl : laws d α b c C τ c₀)
    {s : Trials W α b first c C → Wave → Smooth → Prop}
    {u : ℕ → Trials W α b first c C → Stage b → Wave → Smooth → Prop}
    (hs : firstChoice (seedRule W s) d b τ)
    (hn : ∀ i, i+1 ≤ n → nextChoice (stepRule W u) d α c C τ c₀ i)
    (hp : ∀ p : ℕ → Entry (Trials W α b first c C) b, phased W s u d α c C τ c₀ n p →
      ∀ x, agrees n p x → prefixEstimates hα hu b first D r R n B x (rowLengths p x)) :
    orderedUpdate hα hu b first c (budget d c₀ C) D r R c C τ W
      (lower α b first C) (upper α b first c) n B := by
  have ha := zero_lt_one.trans hα
  obtain ⟨p,hp'⟩ := exists_chain hd ha ht ht' h₀ hl hs hn
  exact ordered_update_of_chain hα hu hb hf hr hC hroom hl hp' (hp p hp')

/-- Direct version when the admissible families are constructed
recursively on the actual trial box. The chain can depend on both the
row and its clock threshold. -/
theorem from_chains_ordered (hα : 1 < α) (hu : α < 2) (hb : 40 ≤ b)
    (hf : 0 < first) (hr : 0 < r) (hR : 0 < R) (hD : 0 < D)
    (hc : 0 < c) (hc' : c ≤ 1) (hC : 1 ≤ C) (hroom : room α b c)
    (ht : 0 < τ) (hl : laws d α b c C τ c₀)
    (hW : ∀ i, (W i).profiles.Nonempty) (hcap : caps b first W)
    (h : ∀ n, ∃ᶠ B : ℝ in atTop,
      ∃ (s : Trials W α b first c C → Wave → Smooth → Prop)
        (u : ℕ → Trials W α b first c C → Stage b → Wave → Smooth → Prop)
        (p : ℕ → Entry (Trials W α b first c C) b), phased W s u d α c C τ c₀ n p ∧
          ∀ x, agrees n p x → prefixEstimates hα hu b first D r R n B x (rowLengths p x)) :
    ∃ (B : ℕ → ℝ) (z : ℕ → Trials W α b first c C),
      SingularLimit α (T b) (fun n => datum n (z n))
        (fun n => Clock.transported hα hu.le (B n) (datum n (z n))) := by
  refine from_update_ordered hα hu hb hf hc (budget_pos (d := d) (c₀ := c₀) hC)
    hD hr hR hc (zero_lt_one.trans_le hC) ht hW hcap
    (lower_le_upper (zero_lt_one.trans hα) hc' hC) ?_
  intro n
  refine (h n).mono fun B hB => ?_
  obtain ⟨_,_,_,hph,hp⟩ := hB
  exact ordered_update_of_chain hα hu (by linarith : 0 < b) hf hr hC hroom hl hph hp

/-- The seed and each admissible one-step choice are needed only in
their own finite problem, along any unbounded set of clock thresholds
that may depend on the row. There is no commuting limit of updates. -/
theorem from_steps_ordered (hα : 1 < α) (hu : α < 2) (hb : 40 ≤ b)
    (hf : 0 < first) (hr : 0 < r) (hR : 0 < R) (hD : 0 < D)
    (hc : 0 < c) (hc' : c ≤ 1) (hC : 1 ≤ C) (hroom : room α b c) (hd : d.good)
    (ht : 0 < τ) (ht' : τ ≤ 1) (h₀ : 0 < c₀) (hl : laws d α b c C τ c₀)
    (hW : ∀ i, (W i).profiles.Nonempty) (hcap : caps b first W)
    (h : ∀ n, ∃ᶠ B : ℝ in atTop,
      ∃ (s : Trials W α b first c C → Wave → Smooth → Prop)
        (u : ℕ → Trials W α b first c C → Stage b → Wave → Smooth → Prop),
        firstChoice (seedRule W s) d b τ ∧
        (∀ i, i+1 ≤ n → nextChoice (stepRule W u) d α c C τ c₀ i) ∧
        ∀ p : ℕ → Entry (Trials W α b first c C) b, phased W s u d α c C τ c₀ n p →
          ∀ x, agrees n p x → prefixEstimates hα hu b first D r R n B x (rowLengths p x)) :
    ∃ (B : ℕ → ℝ) (z : ℕ → Trials W α b first c C),
      SingularLimit α (T b) (fun n => datum n (z n))
        (fun n => Clock.transported hα hu.le (B n) (datum n (z n))) := by
  refine from_update_ordered hα hu hb hf hc (budget_pos (d := d) (c₀ := c₀) hC)
    hD hr hR hc (zero_lt_one.trans_le hC) ht hW hcap
    (lower_le_upper (zero_lt_one.trans hα) hc' hC) ?_
  intro n
  refine (h n).mono fun B hB => ?_
  obtain ⟨_,_,hs,hn,hp⟩ := hB
  exact ordered_update_of_steps hα hu (by linarith : 0 < b) hf hr hC hroom hd ht.le ht'
    h₀ hl hs hn hp

end GsqgSingular.StripLimit

/- Jianuo Xu, CC BY 4.0. -/
module

public import GsqgSingular.EarlyEnergyError
public import GsqgSingular.GlobalEnergyVelocity

@[expose] public section

/-!
# From physical Fréchet bounds to the energy jets

The conversion has no order-dependent factor. It works locally near a
point for the exterior comparison and globally for the two known drifts
and the joining trace.
-/

noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology ContDiff
namespace GsqgSingular.EarlyEnergy
open StripTimes PacketBudget
open GlobalEnergy (Word jet step axis proj proj_le)

variable {m : ℕ} {f : Field} {F G : Point → Point} {x : Point} {B : ℝ} {w : Word}

theorem vectors_norm (w : Word) (j : Fin w.length) : ‖vectors w j‖ = 1 := by
  induction w with
  | nil => exact Fin.elim0 j
  | cons i w ih =>
    revert j
    change ∀ j : Fin (w.length+1), ‖vectors (i::w) j‖ = 1
    intro j
    cases j using Fin.cases with
    | zero => cases i <;> simp [vectors,axis,Prod.norm_def]
    | succ k => simpa only [vectors,Fin.cons_succ] using ih k

theorem vectors_apply {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : Point → E) (w : Word) (x : Point) :
    ‖iteratedFDeriv ℝ w.length F x (vectors w)‖ ≤ ‖iteratedFDeriv ℝ w.length F x‖ := by
  simpa only [vectors_norm, Finset.prod_const_one, mul_one] using
    (iteratedFDeriv ℝ w.length F x).le_opNorm (vectors w)

theorem local_vectors (hf : ContDiffAt ℝ m f x) (hw : w.length ≤ m) :
    jet 1 w f x = iteratedFDeriv ℝ w.length f x (vectors w) := by
  obtain ⟨g,hg,he⟩ := representative hf
  rw [(jet_local he w).eq_of_nhds, (he.iteratedFDeriv ℝ w.length).eq_of_nhds,
    jet_vectors hg hw]

theorem Cb.of_frechet (hf : ContDiff ℝ m f)
    (h : ∀ n ≤ m, ∀ y, ‖iteratedFDeriv ℝ n f y‖ ≤ B) : Cb m f B := by
  refine ⟨hf,(norm_nonneg _).trans (h 0 (Nat.zero_le _) 0),?_⟩
  intro w hw y
  rw [jet_vectors hf hw,← Real.norm_eq_abs]
  exact (vectors_apply _ _ _).trans (h _ hw _)

theorem coord_eq (F : Point → Point) (j : Bool) : coord F j = (proj j) ∘ F := by
  cases j <;> rfl

theorem coord_bound (hf : ContDiffAt ℝ m F x) (hw : w.length ≤ m) (j : Bool) :
    |jet 1 w (coord F j) x| ≤ ‖iteratedFDeriv ℝ w.length F x‖ := by
  rw [coord_eq,local_vectors ((proj j).contDiff.contDiffAt.comp x hf) hw,
    ContinuousLinearMap.iteratedFDeriv_comp_left _ hf (by exact_mod_cast hw)]
  exact (proj_le j _).trans (vectors_apply F w x)

theorem Cb.of_field (hf : ContDiff ℝ m F)
    (h : ∀ n ≤ m, ∀ y, ‖iteratedFDeriv ℝ n F y‖ ≤ B) (j : Bool) :
    Cb m (coord F j) B := by
  refine ⟨?_,(norm_nonneg _).trans (h 0 (Nat.zero_le _) 0),fun w hw y =>
    (coord_bound hf.contDiffAt hw j).trans (h _ hw y)⟩
  rw [coord_eq]
  exact (proj _).contDiff.comp hf

theorem AtPoint.of_field (hf : ContDiffAt ℝ m F x)
    (h : ∀ n ≤ m, ‖iteratedFDeriv ℝ n F x‖ ≤ B) (j : Bool) :
    AtPoint m x (coord F j) B := by
  refine ⟨?_,(norm_nonneg _).trans (h 0 (Nat.zero_le _)),fun w hw =>
    (coord_bound hf hw j).trans (h _ hw)⟩
  rw [coord_eq]
  exact (proj _).contDiff.contDiffAt.comp x hf

theorem AtPoint.of_comparison (hf : ContDiffAt ℝ m F x) (hg : ContDiffAt ℝ m G x)
    (h : ∀ n ≤ m, ‖iteratedFDeriv ℝ n G x - iteratedFDeriv ℝ n F x‖ ≤ B)
    (j : Bool) : AtPoint m x (coord (F-G) j) B := by
  refine of_field (hf.sub hg) ?_ j
  intro n hn
  change ‖iteratedFDeriv ℝ n (F-G) x‖ ≤ B
  rw [iteratedFDeriv_sub_apply
    (hf.of_le (show (n : ℕ∞ω) ≤ m by exact_mod_cast hn))
    (hg.of_le (show (n : ℕ∞ω) ≤ m by exact_mod_cast hn)),norm_sub_rev]
  exact h n hn

/-- For a prepared velocity O = ζ V♯ on the wider collar, the comparison
is used only on the smaller collar, strictly inside the former. -/
theorem AtPoint.of_mask {O : Point → Point} (hx : band x)
    (he : ∀ y : Point, 70/100 ≤ |y.2| → |y.2| ≤ 130/100 → O y = G y)
    (hf : ContDiffAt ℝ m F x) (hg : ContDiffAt ℝ m G x)
    (h : ∀ n ≤ m, ‖iteratedFDeriv ℝ n G x - iteratedFDeriv ℝ n F x‖ ≤ B)
    (j : Bool) : AtPoint m x (coord (F-O) j) B := by
  refine (of_comparison hf hg h j).cong ?_
  have h₁ : 70/100 < |x.2| := by linarith only [hx.1]
  have h₂ : |x.2| < 130/100 := by linarith only [hx.2]
  filter_upwards [continuous_snd.abs.continuousAt.eventually (lt_mem_nhds h₁),
    continuous_snd.abs.continuousAt.eventually (gt_mem_nhds h₂)] with y hy₁ hy₂
  rw [coord,coord,Pi.sub_apply,Pi.sub_apply,he y (le_of_lt hy₁) (le_of_lt hy₂)]

theorem Stream.Exterior.of_mask {s : Stream} {p : Tuning} {l S : ℝ} {V Vsharp Y : Velocity}
    (hV : ∀ t ∈ Icc 0 S, ∀ x ∈ strip (boxSize p.α l), |x.2| ≤ 2 →
      ContDiffAt ℝ m (V t) x)
    (hsharp : ∀ t ∈ Icc 0 S, ContDiff ℝ m (Vsharp t))
    (h : ∀ t ∈ Icc 0 S, ∀ n ≤ m, ∀ x : Point, |x.1| ≤ boxSize p.α l → |x.2| ≤ 2 →
      ‖iteratedFDeriv ℝ n (Vsharp t) x - iteratedFDeriv ℝ n (V t) x‖ ≤
        exp (-50000*p.M l))
    (ho : ∀ t ∈ Icc 0 S, ∀ y : Point, 70/100 ≤ |y.2| → |y.2| ≤ 130/100 →
      s.O t y = Vsharp t y)
    (hy : ∀ t ∈ Icc 0 S, ∀ y : Point, 70/100 ≤ |y.2| → |y.2| ≤ 130/100 →
      s.Y t y = Y t y) : s.Exterior p l S V Y m := by
  constructor
  · intro t ht x hx hb j
    have h₂ : |x.2| ≤ 2 := by linarith only [hb.2]
    exact AtPoint.of_mask hb (ho _ ht) (hV _ ht _ hx h₂) (hsharp _ ht).contDiffAt
      (fun n hn => h t ht n hn x hx h₂) j
  intro t ht y hb
  exact hy _ ht _ (by linarith only [hb.1]) (by linarith only [hb.2])

end GsqgSingular.EarlyEnergy

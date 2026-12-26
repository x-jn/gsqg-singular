/- Jianuo Xu, 2026. CC BY 4.0.
   The identification of the horizontal derivative uses FlowFrame.lean. -/
module

public import GsqgSingular.FirstProfileFree
public import GsqgSingular.FlowFrame

@[expose] public section

/-!
# The differential of the true unforced first-strip flow

The scalar is centered once at time zero. Evenness fixes the origin
on the whole slab, so the variational equation there is precisely
the moving-frame equation measured at the origin.
-/

noncomputable section
namespace GsqgSingular.FirstProfile

open Set Filter TorusFlow Scales MovingFrame
open scoped Topology

variable {α S c C δ b M γ f : ℝ} {θ g : Path} {u : Velocity}
  {q : Field} {v : FrameChain.WaveBounds} {J : ℕ → ℝ}

def horizontalLength (h : Solves α q S θ u) (t : Icc 0 S) :=
  let w := fderiv ℝ (TorusFlow.flow (of_solves h) (TorusFlow.start (of_solves h)) t) 0 (1,0)
  Real.sqrt (dot w w)

theorem horizontalLength_eq (ha : 1 < α) (hu : α ≤ 2) (h : Solves α q S θ u)
    (hq : Function.Even q) {A : ℝ → Mat} (F : Frame S A)
    (hm : ∀ r ∈ Icc 0 S, A r = fderiv ℝ (u r) 0) (t : Icc 0 S) :
    horizontalLength h t = F.g t := by
  let X := tracePath (of_solves h) (TorusFlow.start (of_solves h)) 0
  have hx (r) (hr : r ∈ Icc 0 S) : X r = 0 :=
    FlowReflection.origin_fixed ha hu h hq _ ⟨r,hr⟩
  have hm' (r) (hr : r ∈ Icc 0 S) : A r = fderiv ℝ (u r) (X r) := by
    rw [hx r hr,hm r hr]
  have hc := F.physical_column (X := X) h
    (trace_solves (of_solves h) (TorusFlow.start (of_solves h)) 0) hm' t
  rw [hx 0 (left_mem_Icc.mpr h.positive.le)] at hc
  unfold horizontalLength
  rw [hc]
  exact F.column_length t.property

theorem initial_growth (ha : 1 < α) (hu : α < 2) (hv : v.good) :
    ∃ c C : ℝ, 0 < c ∧ 1 ≤ C ∧
      ∀ᶠ b : ℝ in atTop, ∀ {δ f γ M : ℝ} {J : ℕ → ℝ} {g : Path},
      0 < δ → δ ≤ 1 → State α b δ f γ M v J 0 g →
      Datum (datum α δ g) ∧ Function.Even (datum α δ g) ∧
      ∃ h : Solves α (datum α δ g) (T b) (centeredPath α δ g) (fullVelocity α δ g),
      (∀ t ∈ Icc 0 (T b), centeredPath α δ g t 0 - centeredPath α δ g t (0,Real.pi) = δ^α) ∧
      horizontalLength h ⟨T b,right_mem_Icc.mpr (T_pos b).le⟩ ∈
        Icc (Real.exp (c*L b 0)) (Real.exp (C*L b 0)) := by
  have hf₀ := hv.2.2.1
  have hf₁ := hf₀.trans_le hv.2.2.2.1
  obtain ⟨c,C,hc,_,hC,hinit⟩ := FirstStretch.first_strip hv.1 hv.2.1 hf₀ hf₁
  refine ⟨c,C,hc,hC,?_⟩
  have hL : Tendsto (fun b => L b 0) atTop atTop := by
    simpa only [L_zero] using Real.tendsto_exp_atTop
  filter_upwards [hL.eventually hinit] with b hb
  intro δ f γ M J g hδ hd H
  obtain ⟨hq,he,h,hr⟩ := H.physical_solution ha hu hδ hd
  refine ⟨hq,he,h,hr,?_⟩
  let τ := Stretch.window v.hi
  have hτ : 0 < τ := by unfold τ Stretch.window; positivity
  obtain ⟨hf,hv'⟩ := H.first τ
  obtain ⟨⟨F⟩,hF⟩ := hb f τ hf.1 hf.2 hτ le_rfl (matrix α δ g) 0 hv'
  have hm (r) (_hr : r ∈ Icc 0 (T b)) :
      (matrix α δ g + (0 : ℝ → Mat)) r = fderiv ℝ (fullVelocity α δ g r) 0 := by
    exact congrFun (add_zero (matrix α δ g)) r
  rw [horizontalLength_eq ha hu.le h he F hm]
  exact (hF F).grow

end GsqgSingular.FirstProfile

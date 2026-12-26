/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.CausalObservedAxisLimit
public import GsqgSingular.CausalObservedColumn

@[expose] public section

/-!
# The true direction before loss of smoothness

A curve in the smooth initial-data topology gives a continuous direction
at each fixed positive time in the domain of existence. Vertical shear
estimates suffice to identify a continuous one-sided limiting direction
at a singular time without assuming convergence of derivatives there.
-/

noncomputable section
open Set Filter
open scoped Topology
namespace GsqgSingular.Causal.Observed.Turn
open SmoothStability TorusFlow MovingFrame Scales FrameChain

variable {α S b K κ c C τ : ℝ} {θ : Path} {u : Velocity}

def columnAt (hS : 0 < S) (t : Icc 0 S) (f : domain α S) : Point :=
  fderiv ℝ (flow (of_solves (solves f)) ⟨0,left_mem_Icc.mpr hS.le⟩ t) 0 (1,0)

def axisAt (hS : 0 < S) (t : Icc 0 S) (f : domain α S) :=
  FrameExistence.axis (columnAt hS t f)

theorem columnAt_ne (hS : 0 < S) (t : Icc 0 S) (f : domain α S) :
    columnAt hS t f ≠ 0 := by
  have hd := (FlowJacobian.flow_jacobian (solves f) ⟨0,left_mem_Icc.mpr hS.le⟩ t).det 0
  rw [FlowJacobian.det_eq] at hd
  intro h
  unfold columnAt at h
  rw [h] at hd
  simp [FlowJacobian.wedge] at hd

theorem axisAt_continuous (ha : 1 < α) (hu : α ≤ 2) (hS : 0 < S) (t : Icc 0 S) :
    Continuous (axisAt (α := α) hS t) := by
  let a : Icc 0 S := ⟨0,left_mem_Icc.mpr hS.le⟩
  have hc := family_flow (fun f => of_solves (solves f)) (active_family ha hu S)
    (continuous_const (y := a)) (continuous_const (y := t))
  have hD : Continuous (columnAt (α := α) hS t) :=
    (hc.deriv.continuous.comp (continuous_id.prodMk (continuous_const (y := (0:Point))))).clm_apply
      continuous_const
  have hL : Continuous (fun f : domain α S => FrameExistence.length (columnAt hS t f)) := by
    unfold FrameExistence.length dot
    exact ((hD.fst.mul hD.fst).add (hD.snd.mul hD.snd)).sqrt
  exact (hL.inv₀ (fun f => (FrameExistence.length_pos (columnAt_ne hS t f)).ne')).smul hD

theorem axisAt_eq (ha : 1 < α) (hu : α ≤ 2) (hS : 0 < S) (t : Icc 0 S) (f : domain α S)
    (h : Solves α f.val.val S θ u) :
    axisAt hS t f =
      FrameExistence.axis (fderiv ℝ (flow (of_solves h) (TorusFlow.start (of_solves h)) t) 0 (1,0)) := by
  unfold axisAt columnAt
  exact congrArg (fun F : Point ≃ Point => FrameExistence.axis (fderiv ℝ F 0 (1,0)))
    (flow_congr _ (of_solves h) (Stability.unique_closed ha hu (solves f) h).2
      (TorusFlow.start (of_solves h)) t)

theorem axisAt_frame (ha : 1 < α) (hu : α ≤ 2) (hS : 0 < S) (hST : S ≤ T b)
    (t : Icc 0 S) (f : domain α S) (h : Solves α f.val.val (T b) θ u)
    (y : Stage b) (h₀ : ∀ r ∈ Icc 0 S, u r 0 = 0)
    (hM : ∀ r ∈ Icc 0 S, y.M r = fderiv ℝ (u r) 0) :
    axisAt hS t f = y.F.e t := by
  have h' := Lifetime.restrict h hS hST
  have hsub : Icc 0 S ⊆ Icc 0 (T b) := Icc_subset_Icc_right hST
  have hX : Trajectory S u (fun _ => 0) := by
    intro r hr
    rw [h₀ _ hr]
    exact hasDerivWithinAt_const _ _ _
  have hY : FlowJacobian.Variation S u (fun _ => 0) (fun r => y.F.g r • y.F.e r) := by
    intro r hr
    rw [← hM _ hr]
    exact (y.F.first_column (hsub hr)).mono hsub
  have he := FlowJacobian.forward_variation h' hX hY t
  rw [y.F.g_zero,y.F.e_zero,one_smul] at he
  rw [axisAt_eq ha hu hS t f h',he,FrameExistence.axis,FrameExistence.length,
    y.F.column_length (hsub t.property),inv_smul_smul₀ (y.F.positive _ (hsub t.property)).ne']

/-- The curve on the half-open interval is computed using a closed
slab strictly shorter than the target horizon, at every smooth time. -/
def activeDirection (f : Smooth)
    (h : ∀ S, 0 < S → S < T b → ExistsThrough α f.val S) (t : ℝ) : Point :=
  if ht : t ∈ Ico 0 (T b) then
    let S := (t + T b)/2
    have hs : t < S := by unfold S; linarith [ht.2]
    have hp := ht.1.trans_lt hs
    have hs' : S < T b := by unfold S; linarith [ht.2]
    axisAt (α := α) hp ⟨t,ht.1,hs.le⟩ ⟨f,h S hp hs'⟩
  else 0

theorem frame_tendsto (ha : 1 < α) (hu : α ≤ 2) {f : Smooth} {g : ℕ → Smooth}
    {θ : ℕ → Path} {u : ℕ → Velocity} {y : ℕ → Stage b}
    (hf : ∀ S, 0 < S → S < T b → ExistsThrough α f.val S)
    (hg : Tendsto g atTop (𝓝 f)) (h : ∀ n, Solves α (g n).val (T b) (θ n) (u n))
    (h₀ : ∀ n r, r ∈ Icc 0 (T b) → u n r 0 = 0)
    (hM : ∀ n r, r ∈ Icc 0 (T b) → (y n).M r = fderiv ℝ (u n r) 0)
    (t : ℝ) (ht : t ∈ Ico 0 (T b)) :
    Tendsto (fun n => (y n).F.e t) atTop (𝓝 (activeDirection f hf t)) := by
  let S := (t + T b)/2
  have hs : t < S := by unfold S; linarith [ht.2]
  have hp := ht.1.trans_lt hs
  have hs' : S < T b := by unfold S; linarith [ht.2]
  let z : Icc 0 S := ⟨t,ht.1,hs.le⟩
  let f' : domain α S := ⟨f,hf S hp hs'⟩
  let g' : ℕ → domain α S := fun n => ⟨g n,θ n,u n,Lifetime.restrict (h n) hp hs'.le⟩
  have hg' : Tendsto g' atTop (𝓝 f') := tendsto_subtype_rng.mpr hg
  rw [activeDirection,dite_eq_left ht]
  have hsub : Icc 0 S ⊆ Icc 0 (T b) := Icc_subset_Icc_right hs'.le
  exact ((axisAt_continuous ha hu hp z).continuousAt.tendsto.comp hg').congr
    (fun n => axisAt_frame ha hu hp hs'.le z (g' n) (h n) (y n)
      (fun r hr => h₀ n r (hsub hr)) (fun r hr => hM n r (hsub hr)))

theorem active_limit (ha : 1 < α) (hu : α ≤ 2) {f : Smooth} {g : ℕ → Smooth}
    {θ : ℕ → Path} {u : ℕ → Velocity} {y : ℕ → ℕ → Stage b} {N : ℕ → ℕ}
    (hf : ∀ S, 0 < S → S < T b → ExistsThrough α f.val S)
    (hg : Tendsto g atTop (𝓝 f)) (h : ∀ n, Solves α (g n).val (T b) (θ n) (u n))
    (h₀ : ∀ n r, r ∈ Icc 0 (T b) → u n r 0 = 0)
    (hM : ∀ n r, r ∈ Icc 0 (T b) → (y n (N n)).M r = fderiv ℝ (u n r) 0)
    (hN : Tendsto N atTop atTop) (hb : 8 ≤ b) (hK : 0 < K)
    (hs : ∀ n, Steps b K κ (N n) (y n))
    (hm : ∀ n, ∀ i ≤ N n, (y n i).admissible c C τ i) :
    ∃ w : ℝ → Point, EqOn w (activeDirection f hf) (Ico 0 (T b)) ∧
      ContinuousOn w (Icc 0 (T b)) ∧
      TendstoUniformlyOn (fun n => (y n (N n)).F.e) w atTop (Icc 0 (T b)) ∧
      (∀ t ∈ Icc 0 (T b), dot (w t) (w t) = 1) ∧
      ∀ i t, t ∈ Icc 0 (T b) → ∀ s ∈ Icc 0 (T b),
        ‖w t-w s‖ ≤ 4*K*size b (i+1) + 2*(C*H b i)*|t-s| :=
  (drift_of_rows hN hb hK hs hm).limit hb
    (frame_tendsto (y := fun n => y n (N n)) ha hu hf hg h h₀ hM)
    (fun n t ht => (y n (N n)).F.unit t ht)

end GsqgSingular.Causal.Observed.Turn

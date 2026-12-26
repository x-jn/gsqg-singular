/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.CausalObservedFamily
public import GsqgSingular.BareTangentFlow
public import GsqgSingular.OldFlowFundamental
public import GsqgSingular.FrameExistence

@[expose] public section

/-!
# Area and strain of the partial flows

Each partial velocity is trace-free even on a trial, where it need not
be the velocity of an active scalar solution. Its two-time flow has
Jacobian one. On a recovered prefix the frame stretch agrees with the
length of the image of the horizontal vector under the actual partial
flow differential.
-/

noncomputable section
open Set
open scoped ContDiff
namespace GsqgSingular.Causal.Observed

open TorusFlow FlowJacobian MovingFrame
open BareTangent (track track_family track_variational time_continuous)

section
variable {T : ℝ} {u : Velocity}

theorem wedge_preserved {A : ℝ → Mat} {X Y : ℝ → Point}
    (hX : ContinuousOn X (Icc 0 T)) (hY : ContinuousOn Y (Icc 0 T))
    (hdX : ∀ r ∈ Ioo 0 T, HasDerivAt X (A r (X r)) r)
    (hdY : ∀ r ∈ Ioo 0 T, HasDerivAt Y (A r (Y r)) r)
    (ht : ∀ r ∈ Ioo 0 T, traceless (A r)) (a b : Icc 0 T) :
    FlowJacobian.wedge (X b) (Y b) = FlowJacobian.wedge (X a) (Y a) := by
  let w := fun r => FlowJacobian.wedge (X r) (Y r)
  have hc : ContinuousOn w (Icc 0 T) := (hX.fst.mul hY.snd).sub (hY.fst.mul hX.snd)
  have hd (r) (hr : r ∈ Ioo 0 T) : HasDerivAt w 0 r :=
    (wedge_derivative (hdX r hr) (hdY r hr)).congr_deriv (FrameExistence.wedge_trace (ht r hr) _ _)
  have hz (s : Icc 0 T) : w s = w 0 := by
    rcases s.property.1.eq_or_lt with he | hp
    · rw [← he]
    obtain ⟨_,_,he⟩ := exists_hasDerivAt_eq_slope w (fun _ => 0) hp
      (hc.mono (Icc_subset_Icc_right s.property.2))
      (fun r hr => hd r ⟨hr.1,hr.2.trans_le s.property.2⟩)
    rw [sub_zero,eq_div_iff hp.ne',zero_mul] at he
    exact sub_eq_zero.mp he.symm
  exact (hz b).trans (hz a).symm

def column (h : Regular T u) (a : Icc 0 T) (x v : Point) (r : ℝ) : Point :=
  fderiv ℝ (track h a r) x v

theorem column_self (h : Regular T u) (a : Icc 0 T) (x v : Point) :
    column h a x v a = v := by
  have he : track h a a = id := funext (trace_start h a)
  rw [column,he,fderiv_id]
  rfl

theorem column_continuous (h : Regular T u) (hc : Family (fun s : Icc 0 T => u s))
    (a : Icc 0 T) (x v : Point) : ContinuousOn (column h a x v) (Icc 0 T) :=
  (time_continuous (track_family h hc a).deriv x).clm_apply continuousOn_const

theorem unit_jacobian (h : Regular T u) (hc : Family (fun s : Icc 0 T => u s))
    (ht : ∀ s ∈ Icc 0 T, ∀ z, traceless (fderiv ℝ (u s) z)) (a b : Icc 0 T) :
    UnitJacobian (flow h a b) := by
  refine ⟨(flow_spatial h hc a b).1,fun x => ?_⟩
  rw [det_eq]
  refine (wedge_preserved (A := fun r => fderiv ℝ (u r) (track h a r x))
    (column_continuous h hc a x (1,0)) (column_continuous h hc a x (0,1))
    (fun _ hr => track_variational h hc a x (1,0) hr)
    (fun _ hr => track_variational h hc a x (0,1) hr)
    (fun r hr => ht r (Ioo_subset_Icc_self hr) _) a b).trans ?_
  rw [column_self,column_self]
  norm_num [FlowJacobian.wedge]

theorem flow_column (h : Regular T u) (hc : Family (fun s : Icc 0 T => u s))
    (ht : ∀ s ∈ Icc 0 T, ∀ z, traceless (fderiv ℝ (u s) z)) (a b : Icc 0 T)
    (x : Point) {Y : ℝ → Point} (hY : ContinuousOn Y (Icc 0 T))
    (hdY : ∀ r ∈ Ioo 0 T, HasDerivAt Y (fderiv ℝ (u r) (track h a r x) (Y r)) r) :
    fderiv ℝ (flow h a b) x (Y a) = Y b := by
  let A := fun r => fderiv ℝ (u r) (track h a r x)
  have hA : ∀ r ∈ Ioo 0 T, traceless (A r) := fun r hr => ht r (Ioo_subset_Icc_self hr) _
  have hv (v : Point) (r) (hr : r ∈ Ioo 0 T) :
      HasDerivAt (column h a x v) (A r (column h a x v r)) r :=
    track_variational h hc a x v hr
  have he := wedge_preserved (A := A) hY (column_continuous h hc a x (0,1))
    hdY (hv _) hA a b
  have hf := wedge_preserved (A := A) (column_continuous h hc a x (1,0)) hY
    (hv _) hdY hA a b
  have hw : FlowJacobian.wedge (column h a x (1,0) b) (column h a x (0,1) b) = 1 := by
    have hd := (unit_jacobian h hc ht a b).det x
    rw [det_eq] at hd
    exact hd
  have hg := OldFlow.basis_identity hw (Y b)
  rw [OldFlow.inverse_apply,he,hf,column_self,column_self,OldFlow.columns_apply] at hg
  rw [vector_components]
  simp only [FlowJacobian.wedge,mul_one,zero_mul,mul_zero,one_mul,sub_zero] at hg
  exact hg

end

section
variable {α T : ℝ} {Ω : ℕ → Schauder.Window} {lo hi : ℕ → ℝ}

theorem trial_jacobian (ha : 1 < α) (hu : α < 2) (B : ℝ) (hT : 0 < T) (n : ℕ)
    (x : Schauder.Trials Ω lo hi) (i : ℕ) (a b : Icc 0 T) :
    UnitJacobian (flow (speed_trial ha hu.le B hT n x i) a b) :=
  unit_jacobian _ (speed_slices ha hu.le B hT n x i (le_refl T))
    (fun _ ht => speed_trace ha hu B hT n x i ht) a b

end

open Scales FrameChain FiniteHistory PV

variable {α b first S B c C : ℝ} {ha : 1 < α} {hu : α < 2}
  {Ω : ℕ → Schauder.Window} {n i : ℕ} {x : TrialUpdate.Trials Ω α b first c C} {y : Stage b}

theorem old_jacobian (hp : FiniteHistory.physical ha hu n B x S) (hs : S ≤ T b) (i : ℕ)
    (a u : Icc 0 S) : UnitJacobian (flow (speed_regular hp hs i) a u) :=
  unit_jacobian _ (speed_slices ha hu.le B (T_pos b) n x i hs)
    (fun _ ht => speed_trace ha hu B (T_pos b) n x i (Icc_subset_Icc_right hs ht)) a u

theorem old_column (hp : FiniteHistory.physical ha hu n B x S) (hs : S ≤ T b)
    (he : EqOn y.M (matrix ha hu.le B (T_pos b) n x i) (Icc 0 S)) (a u : Icc 0 S) :
    fderiv ℝ (flow (speed_regular hp hs i) a u) 0 (y.F.g a • y.F.e a) = y.F.g u • y.F.e u := by
  have hsub : Icc 0 S ⊆ Icc 0 (T b) := Icc_subset_Icc_right hs
  refine flow_column (Y := fun r => y.F.g r • y.F.e r) (speed_regular hp hs i)
    (speed_slices ha hu.le B (T_pos b) n x i hs)
    (fun _ ht => speed_trace ha hu B (T_pos b) n x i (hsub ht)) a u 0 ?_ ?_
  · exact HasDerivWithinAt.continuousOn (fun r hr => (y.F.first_column (hsub hr)).mono hsub)
  intro r hr
  have hr' := Ioo_subset_Icc_self hr
  have hz : track (speed_regular hp hs i) a r 0 = 0 :=
    flow_zero (speed_regular hp hs i) a ⟨r,hr'⟩
      (fun _ ht => speed_zero ha hu B (T_pos b) n x i (hsub ht))
  rw [hz,← matrix_speed ha hu.le B (T_pos b) n x i (hsub hr'),← he hr']
  exact (y.F.first_column (hsub hr')).hasDerivAt (Icc_mem_nhds hr.1 (hr.2.trans_le hs))

theorem old_stretch (hp : FiniteHistory.physical ha hu n B x S) (hs : S ≤ T b)
    (he : EqOn y.M (matrix ha hu.le B (T_pos b) n x i) (Icc 0 S)) (u : Icc 0 S) :
    radius (fderiv ℝ (flow (speed_regular hp hs i) (start (speed_regular hp hs i)) u) 0 (1,0)) =
      y.F.g u := by
  have h := old_column hp hs he (start (speed_regular hp hs i)) u
  change fderiv ℝ _ 0 (y.F.g 0 • y.F.e 0) = _ at h
  rw [y.F.g_zero,y.F.e_zero,one_smul] at h
  rw [h]
  simpa only [radius,sqLen,sq,MovingFrame.dot] using
    y.F.column_length (Icc_subset_Icc_right hs u.property)

end GsqgSingular.Causal.Observed

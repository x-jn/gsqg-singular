/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.CausalObservedJoint

@[expose] public section

/-!
# Prescribed lifetime and tangent variables

The observation times for the scaled solution are divided by the
same factor as its lifetime. The deformation matrix is that of the
physical trajectory. The proof uses uniqueness on a closed shorter
interval and rescales the actual two-time flow.
-/

noncomputable section
open Set Filter
namespace GsqgSingular.Causal.Observed.Diagonal

open Scales MovingFrame TorusFlow

variable {α a b P R S : ℝ} {v : Velocity}

def zoom (a : ℝ) (v : Velocity) : Velocity := fun t => a • v (a*t)

theorem scale_flow (ha : 0 < a) (hs : a*R = S) (h : Regular S v) (h' : Regular R (zoom a v))
    (t : Icc 0 S) (r : Icc 0 R) (ht : a*r.val = t.val) :
    ⇑(flow h' (TorusFlow.start h') r) = ⇑(flow h (TorusFlow.start h) t) := by
  funext z
  let X := tracePath h (TorusFlow.start h) z
  have hm : MapsTo (fun s => a*s) (Icc 0 R) (Icc 0 S) := by
    intro s hu
    exact ⟨mul_nonneg ha.le hu.1,(mul_le_mul_of_nonneg_left hu.2 ha.le).trans_eq hs⟩
  have hX : Trajectory R (zoom a v) (fun s => X (a*s)) := by
    intro s hu
    have hD : HasDerivWithinAt (fun r : ℝ => a * r) a (Icc 0 R) s := by
      simpa only [mul_one] using ((hasDerivAt_id' s).const_mul a).hasDerivWithinAt
    exact (trace_solves h (TorusFlow.start h) z _ (hm hu)).scomp s hD hm
  have he : tracePath h' (TorusFlow.start h') z 0 = X (a*0) := by
    rw [mul_zero]
    exact (trace_start h' (TorusFlow.start h') z).trans (trace_start h (TorusFlow.start h) z).symm
  have hsol := trajectory_unique h' (left_mem_Icc.mpr h'.positive.le)
    (trace_solves h' (TorusFlow.start h') z) hX he r.property
  exact hsol.trans (congrArg X ht)

/-- The differential on the preterminal open interval. The outside
value plays no role in the limits. -/
def matrixAt (P : ℝ) (v : Velocity) (h : ∀ S, 0 < S → S < P → Regular S v)
    (t : ℝ) : Mat :=
  if ht : t ∈ Ico 0 P then
    let S := (t+P)/2
    have hs : t < S := by unfold S; linarith [ht.2]
    have hp := ht.1.trans_lt hs
    have hs' : S < P := by unfold S; linarith [ht.2]
    let hv := h S hp hs'
    fderiv ℝ (flow hv (TorusFlow.start hv) ⟨t,ht.1,hs.le⟩) 0
  else 0

theorem matrixAt_scale (ha : 0 < a) (hp : a*P = T b)
    (hv : ∀ S, 0 < S → S < T b → Regular S v)
    (hv' : ∀ S, 0 < S → S < P → Regular S (zoom a v)) :
    (fun t => matrixAt P (zoom a v) hv' (t/a)) = Turn.flowMatrix v hv := by
  funext t
  have he : t/a ∈ Ico 0 P ↔ t ∈ Ico 0 (T b) := by
    rw [mem_Ico,mem_Ico,le_div_iff₀ ha,div_lt_iff₀ ha,zero_mul,mul_comm P,hp]
  by_cases ht : t ∈ Ico 0 (T b)
  · simp only [matrixAt,Turn.flowMatrix,dite_eq_left ht,dite_eq_left (he.mpr ht)]
    have hs : a*((t/a+P)/2) = (t+T b)/2 := by
      rw [← mul_div_assoc,mul_add,mul_div_cancel₀ _ ha.ne',hp]
    apply congrArg (fun F : Point → Point => fderiv ℝ F 0)
    exact scale_flow ha hs _ _ _ _ (mul_div_cancel₀ _ ha.ne')
  simp only [matrixAt,Turn.flowMatrix,dite_eq_right ht,dite_eq_right (mt he.mp ht)]

theorem gradient_scale (ha : 0 < a) (v : Velocity) :
    (fun t => a⁻¹ • fderiv ℝ (zoom a v (t/a)) 0) = (fun t => fderiv ℝ (v t) 0) := by
  funext t
  rw [zoom,mul_div_cancel₀ _ ha.ne',fderiv_const_smul_field,Pi.smul_apply,inv_smul_smul₀ ha.ne']

/-- Genuine derivatives of the maximal velocity and the flow, with
time expressed in units of the original scale. -/
def TangentAt (b P : ℝ) (v : Velocity) : Prop :=
    ∃ h : ∀ S, 0 < S → S < P → Regular S v,
      let a := T b/P
      let F := fun t => matrixAt P v h (t/a)
      let M := fun t => a⁻¹ • fderiv ℝ (v (t/a)) 0
      Turn.Tangent b F M ∧
      Turn.StretchOrders b (fun t => FrameExistence.length (F t (1,0))) ∧
      Turn.Fast b M (fun t => FrameExistence.length (F t (1,0)))

theorem TerminalFlow.rescale (h : TerminalFlow b v) (hp : 0 < P)
    (hr' : ∀ S, 0 < S → S < P → Regular S (zoom (T b / P) v)) :
    TangentAt b P (zoom (T b / P) v) := by
  have ha : 0 < T b / P := div_pos (T_pos b) hp
  obtain ⟨hr,hT,hg,_,_,hfast⟩ := h
  refine ⟨hr',?_⟩
  dsimp only
  rw [matrixAt_scale ha (div_mul_cancel₀ _ hp.ne') hr hr',gradient_scale ha v]
  have hm (t : ℝ) : matrixAt P (zoom (T b/P) v) hr' (t/(T b/P)) = Turn.flowMatrix v hr t :=
    congrFun (matrixAt_scale ha (div_mul_cancel₀ _ hp.ne') hr hr') t
  simp only [hm]
  exact ⟨hT,hg,hfast⟩

def AtTime (α b P : ℝ) : Prop :=
  ∃ (f : Field) (χ : Path) (v : Velocity) (A : ℝ),
    BlowupAt α P f ∧ Function.Even f ∧ Maximal α f χ v ∧ Diverges α χ P ∧
    (∀ t ∈ Icc 0 P, Function.Odd (v t) ∧ (∀ x, ‖v t x‖ ≤ A) ∧ speedSqMean (v t) ≤ 2*A^2) ∧
    TangentAt b P v

theorem Joint.prescribed (h : Joint α b) (hp : 0 < P) : AtTime α b P := by
  obtain ⟨f,hbl,he,χ,v,z,M,A,B,hm,hd,hs,hv,hz,pz,h₀,h₁,hh,hsem,
    hmax,hcrit,hl,ht,hn,hlocal,ho,hphys,hflat,hvalue,hz',hmat,hflow⟩ := h
  let a := T b / P
  have ha : 0 < a := div_pos (T_pos b) hp
  have hs' : a * P = T b := div_mul_cancel₀ _ hp.ne'
  have hf := hbl.rescale hp
  have hm' := Rescale.maximal ha hm
  refine ⟨a • f,_,zoom a v,a*M,hf,(fun x => congrArg (a * ·) (he x)),hm',?_,?_,?_⟩
  · have hdiv := (DatumScale.diverges_iff ha α χ (T b)).mpr hd
    rwa [show T b / a = P from div_div_cancel₀ (T_pos b).ne'] at hdiv
  · intro t htt
    have ht' : a * t ∈ Icc 0 (T b) :=
      ⟨mul_nonneg ha.le htt.1,(mul_le_mul_of_nonneg_left htt.2 ha.le).trans_eq hs'⟩
    have hb : ∀ x, ‖(a • v (a*t)) x‖ ≤ a*M := by
      intro x
      rw [Pi.smul_apply,norm_smul,Real.norm_eq_abs,abs_of_pos ha]
      exact mul_le_mul_of_nonneg_left (hv.2.2.2.2.1 _ ht' x) ha.le
    have hc : Continuous (v (a*t)) :=
      hv.1.comp_continuous (f := fun x => (a*t,x)) (continuous_const.prodMk continuous_id)
        (fun _ => ⟨ht',trivial⟩)
    refine ⟨?_,hb,SmoothTrace.speed_le (hc.const_smul a) hb⟩
    intro x
    simp only [zoom,Pi.smul_apply,(hs _ ht').2 x,smul_neg]
  have hr' : ∀ S, 0 < S → S < P → Regular S (zoom a v) := fun S hS hsp =>
    of_solves (hm'.solves S hS (((ENNReal.ofReal_lt_ofReal_iff hp).mpr hsp).trans_eq hf.2.2.1.symm))
  exact hflow.rescale hp hr'

end GsqgSingular.Causal.Observed.Diagonal

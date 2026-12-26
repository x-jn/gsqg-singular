/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.BareTangentPhysical
public import GsqgSingular.BareTangentSpread
public import GsqgSingular.BareTangentHigher

@[expose] public section

/-!
# A physical finite approximation from bounds on the exterior velocity

There is no geometric norm hypothesis at positive times. A single
family of linear growth bounds gives the moving test directions. A
second derivative estimate on chords gives their comparison, while
higher derivatives are used only on the supporting trajectories.
-/

noncomputable section
open Set
open scoped ContDiff
namespace GsqgSingular.BareTangent
open TorusFlow
open OldFlow (CommonGrowth)
open MovingFrame (Mat)

variable {T w a R h κ ρ C B A ε η J P : ℝ} {U : Velocity} {K : Parameters}
variable {D : ℝ → Set Mat} {S : Set Point} {g : ℝ → ℝ} {f : Field} {L k n : ℕ}

def initialTests (w R h : ℝ) : Set Point := {v | |v.1| ≤ h*R*w ∧ |v.2| ≤ w}

theorem directions_zero (u : Regular T U)
    (hg : ∀ r ∈ Icc 0 T, 0 < g r) (hg₀ : g 0 = 1) (hR : 0 ≤ R)
    (hw : 0 < w) (hh : 0 < h) (hc : Chords u S D g w h κ)
    {z v : Point} (hz : z ∈ transported u S 0) (hv : v ∈ directions u D g w R h 0 z) :
    v ∈ initialTests w R h := by
  have h₀ := (start u).property
  have hs := (sampled u (hc.sample hg hw.le hh.le) (start u) hz).1
  have h₁ : PV.radius v ≤ h*R*(w/g 0) :=
    test_outer hh (fun _ hx => polar_outer ⟨_,hs⟩ h₀ (hg 0 h₀) hw.le hR hx) hv
  rw [hg₀,div_one] at h₁
  have h₂ : |label u w (start u) z v| ≤ 1 := hv.2
  rw [label_eval, show variation u (start u) z v 0 = v by exact variation_self u _ _ _,
    abs_mul,abs_of_pos (inv_pos.mpr hw), inv_mul_le_iff₀ hw,mul_one] at h₂
  exact ⟨(OldFlow.normE_fst _).trans h₁,h₂⟩

theorem concrete_bound (hK : K.Valid T) (u : Regular T U)
    (hu : Family (fun s : Icc 0 T => U s)) (hf : SmoothPeriodic f)
    (hd : IsClosed S) (hs : tsupport f ⊆ S)
    (hG : CommonGrowth D g 0 T R) (hR : 0 ≤ R) (hw : 0 < w) (hh : 1 ≤ h)
    (hg : ∀ r ∈ Icc 0 T, 0 < g r) (hg₀ : g 0 = 1)
    (hδ : ∀ s ∈ Icc 0 T, K.δ s = w / g s)
    (hν : ∀ s ∈ Icc 0 T, K.ν s = -(a / (K.δ s)^K.α))
    (hr : ∀ s ∈ Icc 0 T, K.δ s * h ≤ K.r s)
    (hκ : 0 ≤ κ) (hc : Chords u S D g w h κ)
    (hC : 0 ≤ C) (hρ : 0 ≤ ρ) (hΩ : 1 ≤ C*(L:ℝ)^2*(h*R))
    (hj : ∀ s ∈ Icc 0 T, ∀ z ∈ transported u S s, ScaledJets (U s) z (K.δ s) C ρ L)
    (hε : 0 ≤ ε) (hε' : (1+R)*(C*(L:ℝ)^2*(h*R))^2*ρ ≤ ε)
    (hsmall : T * (4 * (L:ℝ)^2 * ε * (1+ε)^L) ≤ 1)
    (hη : 0 ≤ η) (hη' : T*(R^2*(4*h*R*κ))*(h*R) ≤ η) (ht : (1+η)^L ≤ 2)
    (hA : 1 ≤ A) (hB : 0 < B) (hscale : B*R ≤ A) (hext : ExteriorEstimate K.α B)
    (hbase : Bound S (fun _ => initialTests w R h) A L f 1)
    (hJ : 0 ≤ J) (hcost : ∀ s ∈ Icc 0 T, |K.ν s| * price K.α h R A L ≤ J)
    (hP : 2*T*J ≤ P) (hp₀ : 8*P ≤ 1/2) (hk : 1 ≤ k) (hL : L = k+n)
    (q : Icc 0 T) :
    scaled (K.δ q) k (profile K u f n q) (conversion R A k * 4) ∧
    scaled (K.δ q) (k-1) (residual T a K U (profile K u f n) q)
      (conversion R A (k-1) * (4 * J * ((n:ℝ)+1)^2 * (8*P)^n)) := by
  let V := directions u D g w R h
  have hh' := zero_lt_one.trans_le hh
  have hsample := hc.sample hg hw.le hh'.le
  have hδ' := hK.2.2.1
  have hσ (s) (hst : s ∈ Icc 0 T) : 0 < K.δ s/(1+R) :=
    div_pos (hδ' _ hst) (by positivity)
  have hin (s) (hst : s ∈ Icc 0 T) (z : Point) (hz : z ∈ transported u S s) (v : Point)
      (hv : PV.radius v ≤ K.δ s/(1+R)) : v ∈ V s z := by
    rw [hδ s hst] at hv
    exact test_small hh (div_pos hw (hg _ hst)) hR
      (fun _ h' => polar_inner hG hst hg hw.le h')
      (label_size u hu hG hg hg₀ hw hR hsample ⟨s,hst⟩ hz) hv
  have hout (s) (hst : s ∈ Icc 0 T) (z : Point) (hz : z ∈ transported u S s)
      (v : Point) (hv : v ∈ V s z) : ‖v‖ ≤ h*R*K.δ s := by
    have hsel := (sampled u hsample ⟨s,hst⟩ hz).1
    rw [hδ _ hst]
    exact (PV.norm_le_radius _).trans
      (test_outer hh' (fun _ h' => polar_outer ⟨_,hsel⟩ hst (hg s hst) hw.le hR h') hv)
  have hframe (s) (hst : s ∈ Icc 0 T) : HasFrame (transported u S s) (V s) (K.δ s) h R := by
    rw [hδ _ hst]
    exact test_frame hh (div_pos hw (hg _ hst)) hR
      (fun _ h' => polar_inner hG hst hg hw.le h')
      (fun _ hz => label_size u hu hG hg hg₀ hw hR hsample ⟨s,hst⟩ hz)
  have hgeo (t s : Icc 0 T) (hst : s ≤ t) (z : Point) (hz : z ∈ transported u S t)
      (v : Point) (hv : v ∈ V t z) :=
    directions_transport u hu hG hg hsample t s hst hz hv
  have hp (s) (hst : s ∈ Icc 0 T) : Parallel (transported u S s) (V s) (K.δ s*h) η := by
    rw [hδ _ hst]
    exact hc.parallel hu hG hg hg₀ hR hw hh' hκ hη hη' ⟨s,hst⟩
  have hz₀ : Bound (transported u S 0) (V 0) A L f 1 := by
    intro r hr z hz v hv
    have h₀ : flow u (start u) (start u) z ∈ S :=
      (transported_mem u S (start u) z).mp hz
    rw [flow_identity] at h₀
    exact hbase _ hr _ h₀ v (fun i => directions_zero u hg hg₀ hR hw hh' hc hz (hv i))
  have hhigh (s) (hst : s ∈ Icc 0 T) (z : Point) (hz : z ∈ transported u S s) :=
    higher_of_scaled (hu.slice ⟨s,hst⟩) (hδ' s hst) hC hρ hh'.le hR hΩ hε'
      (hj s hst z hz) (hout s hst z hz)
  obtain ⟨h₁,h₂⟩ := expansion_bound (σ := fun s => K.δ s/(1+R)) (V := V)
    hK u hu hf hd hs hA hB hR hscale hext hh' hR hr hσ hin hout hframe hgeo
    hε hsmall hhigh hη ht hp hJ hcost hP hz₀ hp₀ hk hL q
  have hT := u.positive
  have hP₀ := (show 0 ≤ 2*T*J by positivity).trans hP
  rw [residual_eq hK u hu hf _ _ (hν _ q.property)]
  exact ⟨scaled_of_bound h₁ (by norm_num) hA (profile_support K u hu hd hs n q)
    (hδ' _ q.property) hR (hin _ q.property),
    (scaled_of_bound h₂ (by positivity) hA (remainder_support K u hu hd hs n q)
      (hδ' _ q.property) hR (hin _ q.property)).neg⟩

end GsqgSingular.BareTangent

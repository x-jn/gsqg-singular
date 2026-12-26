/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.YoungStripLateJoined
public import GsqgSingular.GraphLevelPeriodic
public import GsqgSingular.GraphLevelLatticeClock

@[expose] public section

/-!
# Horizontal periodization of the true exterior potential
-/

noncomputable section
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 700000
open Set
open scoped ENNReal
namespace GsqgSingular.YoungStrip
open Horizontal Horizontal.VerticalJet

open Horizontal.Capped
open PreparedYoung (packetGrid)
open PacketBudget (radius)
open LateGraph (Moving)
open GraphLevel.Lattice (graph_eq)
open scoped Real

namespace Late

def cellRep (G : Grid) : ℝ → ℝ := GraphLevel.center G.period_pos

theorem cellRep_mem (G : Grid) (x : ℝ) : cellRep G x ∈ G.cell :=
  abs_le.mp (GraphLevel.abs_center G.period_pos x)

theorem cellRep_bound (G : Grid) (x : ℝ) : |cellRep G x| ≤ π * G.N :=
  (GraphLevel.abs_center G.period_pos x).trans_eq (by unfold Grid.period; ring)

theorem cellRep_translates (G : Grid) (x : ℝ) :
    ∃ n : ℤ, x - n • G.period = cellRep G x :=
  GraphLevel.center_translates G.period_pos x

theorem cellRep_add (G : Grid) (x : ℝ) : cellRep G (x + G.period) = cellRep G x :=
  toIcoMod_add_right G.period_pos (-(G.period/2)) x

theorem cellRep_scale (G : Grid) (x : ℝ) {k : ℝ} (hk : 0 < k) :
    GraphLevel.center (div_pos G.period_pos hk) (x/k) = cellRep G x/k := by
  obtain ⟨n,hn⟩ := cellRep_translates G x
  have hs : cellRep G x ∈ Ico (-(G.period/2)) (-(G.period/2) + G.period) :=
    toIcoMod_mem_Ico G.period_pos _ x
  apply (toIcoMod_eq_iff (div_pos G.period_pos hk)).mpr
  refine ⟨⟨?_,?_⟩,n,?_⟩
  · rw [show -(G.period/k/2) = -(G.period/2)/k by ring]
    exact div_le_div_of_nonneg_right hs.1 hk.le
  · rw [show -(G.period/k/2) + G.period/k = (-(G.period/2) + G.period)/k by ring]
    exact div_lt_div_of_pos_right hs.2 hk
  · rw [← hn,zsmul_eq_mul,zsmul_eq_mul]
    ring

/-- Horizontal copies at spacing G.period/k in physical coordinates. -/
def repeated (G : Grid) (k : ℝ) (φ : Field) : Field :=
  fun p => φ (cellRep G (k*p.1)/k,p.2)

theorem repeated_apply (G : Grid) {k : ℝ} (hk : 0 < k) (φ : Field) (x y : ℝ) :
    repeated G k φ (x/k,y) = φ (cellRep G x/k,y) := by
  simp only [repeated,mul_div_cancel₀ _ hk.ne']

theorem repeated_center (G : Grid) {k : ℝ} (hk : 0 < k) (φ : Field) (x y : ℝ) :
    repeated G k φ (x,y) = φ (GraphLevel.center (div_pos G.period_pos hk) x,y) := by
  have he := cellRep_scale G (k*x) hk
  rw [mul_div_cancel_left₀ _ hk.ne'] at he
  rw [he]
  rfl

theorem repeated_periodic (G : Grid) {k : ℝ} (hk : 0 < k) (φ : Field) (y : ℝ) :
    Function.Periodic (fun x => repeated G k φ (x,y)) (G.period/k) := by
  intro x
  simp only [repeated_center G hk,GraphLevel.center,toIcoMod_add_right]

/-- The translates form an actual summable family. At a seam the two
candidate terms both vanish. -/
theorem repeated_hasSum (G : Grid) {k : ℝ} (hk : 0 < k) (φ : Field)
    (hf : ∀ p : Point, (G.period/k)/2 ≤ |p.1| → φ p = 0) (x y : ℝ) :
    HasSum (fun n : ℤ => φ (x + n * (G.period/k),y)) (repeated G k φ (x,y)) := by
  have hp := div_pos G.period_pos hk
  obtain ⟨n,hn⟩ := GraphLevel.center_translates hp x
  rw [zsmul_eq_mul] at hn
  rw [repeated_center G hk]
  refine (hasSum_ite_eq (-n) (φ (GraphLevel.center hp x,y))).congr_fun ?_
  intro j
  by_cases hj : j = -n
  · subst j
    simp only [ite_true,Int.cast_neg,neg_mul,← sub_eq_add_neg,hn]
  · have hn' : j+n ≠ 0 := mt eq_neg_of_add_eq_zero_left hj
    have hs := outside (half_pos hp) (GraphLevel.abs_center hp x) hn'
    have he : GraphLevel.center hp x + ((j+n:ℤ):ℝ) * (2*(G.period/k/2)) =
        x + j * (G.period/k) := by
      rw [← hn,Int.cast_add]
      ring
    rw [he] at hs
    simp only [ite_eq_right hj,hf (x+j*(G.period/k),y) hs]

/-- The passage to the physical horizontal coordinate preserves the
closed cell, including both representatives of the seam. -/
theorem scaled_cell (G : Grid) {k x : ℝ} (hk : 0 < k) (hx : |x| ≤ π * G.N) :
    |x/k| ≤ G.period/k/2 := by
  rw [abs_div,abs_of_pos hk,show G.period/k/2 = π * G.N / k by unfold Grid.period; ring]
  exact div_le_div_of_nonneg_right hx hk.le

theorem repeated_cell (G : Grid) {k : ℝ} (hk : 0 < k) (φ : Field)
    (hf : ∀ p : Point, G.period/k/2 ≤ |p.1| → φ p = 0)
    {x : ℝ} (hx : |x| ≤ π * G.N) (y : ℝ) :
    repeated G k φ (x/k,y) = φ (x/k,y) := by
  rw [← (repeated_hasSum G hk φ hf (x/k) y).tsum_eq,tsum_eq_single 0]
  · simp
  intro n hn
  have h := outside (half_pos (div_pos G.period_pos hk)) (scaled_cell G hk hx) hn
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at h
  exact hf _ h

section

variable {H l α A k : ℝ} {θ : Field}

theorem Fits.zero (hf : Fits α A H l) (hk : 0 < k) (hK : k ≤ StripTimes.q l ^ A)
    (hd : 1 ≤ radius α 20 l) (hθ : PreparedYoung.confined (StripTimes.q l ^ 2) θ)
    (p : Point) (hp : (packetGrid H l).period/k/2 ≤ |p.1|) :
    PreparedYoung.potential α (radius α 20 l) θ p = 0 := by
  have he : π / PreparedYoung.mesh (packetGrid H l) k =
      (packetGrid H l).period/k/2 := by
    rw [PreparedYoung.mesh,div_div_eq_mul_div,Grid.period]
    ring
  exact PreparedYoung.potential_zero α hd hθ ((hf _ hk hK).trans (he.le.trans hp))

theorem Fits.stream (hf : Fits α A H l) (hk : 0 < k) (hK : k ≤ StripTimes.q l ^ A)
    (hd : 1 ≤ radius α 20 l) (hθ : PreparedYoung.confined (StripTimes.q l ^ 2) θ)
    (Ψb : Field) {x : ℝ} (hx : |x| ≤ π * (packetGrid H l).N) (y : ℝ) :
    (Ψb + repeated (packetGrid H l) k (PreparedYoung.potential α (radius α 20 l) θ))
      (x/k,y) = (Ψb + PreparedYoung.potential α (radius α 20 l) θ) (x/k,y) := by
  rw [Pi.add_apply,Pi.add_apply,repeated_cell _ hk _ (hf.zero hk hK hd hθ) hx]

end

section

variable {Y : Type*} [TopologicalSpace Y] [CompactSpace Y]
    {G : Grid} {W : Weights Y} {J : ℝ≥0∞} {m : ℕ} {ε : ℝ}

theorem field_shift (u : Space G J W (domain ε) m) (t : Y) (y : ℝ) :
    Function.Periodic (fun x => field u t (x,y)) G.period := by
  intro x
  simp only [field,KernelData.graph,Weights.synth_atTime,synth_plain,Capped.periodic]

theorem field_cell (u : Space G J W (domain ε) m) (t : Y) (x y : ℝ) :
    field u t (cellRep G x,y) = field u t (x,y) := by
  obtain ⟨n,h⟩ := cellRep_translates G x
  rw [← h]
  exact (field_shift u t y).sub_zsmul_eq n

theorem graph_field {a : ℝ} (ha : a ≤ 0)
    {V : Weights (GraphLevel.Lattice.Window a)} (u : Space G J V (domain ε) m)
    (t : GraphLevel.Lattice.Window a) (x y : ℝ) :
    GraphLevel.Lattice.graph ha u ((t,x),y) = field u t (x,y) := by
  rw [graph_eq,field,KernelData.graph,Weights.synth_atTime,synth_plain]

end

namespace MovingEstimates

variable {X : Type*} [TopologicalSpace X] {ε α C H l T D : ℝ} {m : ℕ}
    {a : X → Path} {P : Moving} {τ : X → P.Time → Icc 0 T} {L U : X → P.Time → ℝ}
    {g : X → Graph P.W ε C H l m → Graph P.W ε C H l m}
    (h : MovingEstimates P ε α C H l D m a τ L U g) (z : X)
    {u : Graph P.W ε C H l m} (hu : ‖plain P.W ε C H l m u‖ ≤ 1/32)
    (hr : Hermitian u)

include h hu hr

theorem field_periodic (t : P.Time) (x : ℝ) (y : domain ε) :
    field (g z u) t (x,y) = U z t * PreparedYoung.potential α (radius α 20 l)
      (a z (τ z t)) (cellRep (packetGrid H l) x / L z t,y.val + field u t (x,y)) := by
  have h₁ := h.field_physical z hu hr t _ y (cellRep_bound (packetGrid H l) x)
  rwa [field_cell,field_cell] at h₁

theorem graph_periodic (t : P.Time) (x : ℝ) (y : domain ε) :
    GraphLevel.Lattice.graph P.interval (g z u) ((t,x),y) =
      U z t * PreparedYoung.potential α (radius α 20 l) (a z (τ z t))
        (cellRep (packetGrid H l) x / L z t,
          y.val + GraphLevel.Lattice.graph P.interval u ((t,x),y)) := by
  rw [graph_field,graph_field,h.field_periodic z hu hr]

theorem graph_repeated (t : P.Time) {ν : ℝ} (hL : 0 < L z t) (hU : ν * U z t = 1)
    (x : ℝ) (y : domain ε) :
    repeated (packetGrid H l) (L z t) (PreparedYoung.potential α (radius α 20 l)
      (a z (τ z t))) (x / L z t,y.val + GraphLevel.Lattice.graph P.interval u ((t,x),y)) =
      ν * GraphLevel.Lattice.graph P.interval (g z u) ((t,x),y) := by
  rw [repeated_apply _ hL,h.graph_periodic z hu hr,← mul_assoc,hU,one_mul]

/-- Real-space periodization with the actual young source on its full
moving Fourier lattice. Every summand uses the same vertical point. -/
theorem graph_hasSum (t : P.Time) {ν c A : ℝ} (hL : 0 < L z t)
    (hU : ν * U z t = 1) (ha : PreparedYoung.Source c l T a)
    (hd : 1 ≤ radius α 20 l) (hf : Fits α A H l)
    (hM : L z t ≤ StripTimes.q l ^ A) (x : ℝ) (y : domain ε) :
    HasSum (fun n : ℤ => PreparedYoung.potential α (radius α 20 l)
      (a z (τ z t)) (x / L z t + n * ((packetGrid H l).period / L z t),
        y.val + GraphLevel.Lattice.graph P.interval u ((t,x),y)))
      (ν * GraphLevel.Lattice.graph P.interval (g z u) ((t,x),y)) := by
  rw [← h.graph_repeated z hu hr t hL hU x y]
  exact repeated_hasSum _ hL _ (hf.zero hL hM hd (ha.2 z _ (τ z t).property).2.2.1) _ _

end MovingEstimates
end Late
end GsqgSingular.YoungStrip

